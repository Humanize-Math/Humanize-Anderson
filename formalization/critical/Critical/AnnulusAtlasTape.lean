import Critical.AnnulusAtlasSample

/-! A lossless, square integrable record of an unsmoothed Gaussian channel. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel


abbrev Source (n : ℕ) := Fin n → RealTorusL2

def source (n : ℕ) (z : ℕ → Ω) : Source n := fun i => sample W (z i)
def input (n : ℕ) : Directions n →L[ℝ] Source n :=
  ContinuousLinearMap.pi fun i => lift.comp (coord n i)

def place (i : Fin n) : RealTorusL2 →L[ℝ] Source n :=
  ContinuousLinearMap.single ℝ (fun _ : Fin n => RealTorusL2) i

theorem source_measurable (n : ℕ) : Measurable (source W n) :=
  measurable_pi_lambda _ fun _ => (sample_meas W).comp (measurable_pi_apply _)

theorem split (ℓ : Source n →L[ℝ] ℝ) (x : Source n) :
    ℓ x = ∑ i, ℓ (place i (x i)) := by
  rw [← map_sum]
  refine congrArg ℓ ?_
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · exact (Pi.single_eq_same (f:=fun _ : Fin n => RealTorusL2) i (x i)).symm
  · intro j _ hj
    exact Pi.single_eq_of_ne (f:=fun _ : Fin n => RealTorusL2) hj.symm _
  · simp

theorem dual (ℓ : Source n →L[ℝ] ℝ) :
    probe (input n) ℓ = (WithLp.equiv 2 _).symm
      (fun i => probe lift (ℓ.comp (place i))) := by
  apply ext_inner_left ℝ
  intro u
  rw [probe_eval,split ℓ,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ℓ (place i (lift (coord n i u))) =
    ⟪u i,probe lift (ℓ.comp (place i))⟫_ℝ
  rw [coord_apply,probe_eval,ContinuousLinearMap.comp_apply]

private theorem read_coords (f : Fin n → RealTorusL2) (z : ℕ → Ω) :
    (joint W n).read ((WithLp.equiv 2 _).symm f) z = ∑ i, W.evaluate (f i) (z i) := rfl

theorem probe_eval_raw (ℓ : RealTorusL2 →L[ℝ] ℝ) :
    ∀ᵐ z ∂(P : Measure Ω), W.evaluate (probe lift ℓ) z = ℓ (Raw.sample W z) :=
  (linear W).functional (sample_two W) ℓ

theorem probe_record (i : ℕ) (ℓ : RealTorusL2 →L[ℝ] ℝ) :
    ∀ᵐ z ∂ν₀, W.evaluate (probe lift ℓ) (z i) = ℓ (Raw.sample W (z i)) := by
  have hh := (Seed.projection P i).quasiMeasurePreserving.ae (probe_eval_raw W ℓ)
  exact hh

set_option maxHeartbeats 95000 in
theorem test (n : ℕ) : (joint W n).Test (source W n) (input n) := by
  refine ⟨source_measurable W n,fun ℓ => ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i : Fin n => probe_record W i.val (ℓ.comp (place i)))] with z hz
  rw [dual,split ℓ,read_coords]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [source]
  simpa only [ContinuousLinearMap.comp_apply] using hz i

theorem square_source (n : ℕ) : MemLp (source W n) 2 ν₀ := by
  have hi (i : Fin n) : Integrable (fun z => ‖source W n z i‖^2) ν₀ := by
    have hh := sample_two W
    have he := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
    exact ((Seed.projection P i).integrable_comp he.aestronglyMeasurable).mpr he
  have hm := (source_measurable W n).aestronglyMeasurable (μ:=ν₀)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (integrable_finset_sum Finset.univ (fun i _ => hi i)).mono' (hm.norm.pow 2) ?_
  filter_upwards with z
  let R := ∑ i, ‖source W n z i‖^2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖source W n z‖^2 ≤ R
  rw [← Real.le_sqrt (norm_nonneg _) hR]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).mpr
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hR]
  exact Finset.single_le_sum (f:=fun i => ‖source W n z i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Raw
end Critical.Tangent.Cylindrical

