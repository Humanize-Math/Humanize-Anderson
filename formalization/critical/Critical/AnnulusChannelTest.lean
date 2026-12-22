import Critical.AnnulusChannel

/-! Every continuous linear observation of the true recorded tape is Gaussian,
with the adjoint of the smoothing map as its direction. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularDualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem scalar (d : Channel) (ℓ : d.signal →L[ℝ] ℝ) :
    ∀ᵐ z ∂(P : Measure Ω), W.evaluate (probe d.lift ℓ) z = ℓ (d.sample W z) := by
  let b := sampleNoise W d.φ d.pos
  have hi := realSample_two W d.φ d.pos
  have hp : MemLp (d.sample W) 2 (P : Measure Ω) := by
    refine hi.of_le (d.measured W).aestronglyMeasurable ?_
    filter_upwards [b.restricted_value hi] with z hz
    change ‖(d.sample W z).val‖ ≤ _
    exact (congrArg norm hz).le
  exact (b.restricted hi).functional hp ℓ

def inject (a : Fin n → Channel) : Directions n →L[ℝ] Bundle a :=
  ContinuousLinearMap.pi fun i => (a i).lift.comp (coord n i)

def includeSlot (a : Fin n → Channel) (i : Fin n) : (a i).signal →L[ℝ] Bundle a :=
  ContinuousLinearMap.single ℝ (fun i => (a i).signal) i

variable (a : Fin n → Channel) (ℓ : Bundle a →L[ℝ] ℝ)

theorem split (x : Bundle a) :
    ℓ x = ∑ i, ℓ (includeSlot a i (x i)) := by
  rw [← map_sum]
  refine congrArg ℓ ?_
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · exact (Pi.single_eq_same (f:=fun i => (a i).signal) i (x i)).symm
  · intro j _ hj
    exact Pi.single_eq_of_ne (f:=fun i => (a i).signal) hj.symm _
  · simp

instance complete_directions (n : ℕ) : CompleteSpace (Directions n) :=
  inferInstanceAs (CompleteSpace (Fin n → RealTorusL2))

instance countable_directions (n : ℕ) : SecondCountableTopology (Directions n) := by
  letI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact inferInstanceAs (SecondCountableTopology (Fin n → RealTorusL2))

theorem dual :
    probe (inject a) ℓ = (WithLp.equiv 2 _).symm
      (fun i => probe (a i).lift (ℓ.comp (includeSlot a i))) := by
  apply ext_inner_left ℝ
  intro u
  rw [probe_eval,split a ℓ,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ℓ (includeSlot a i ((a i).lift (coord n i u))) =
    ⟪u i,probe (a i).lift (ℓ.comp (includeSlot a i))⟫_ℝ
  rw [coord_apply,probe_eval,ContinuousLinearMap.comp_apply]

private theorem read_coords (f : Fin n → RealTorusL2) (z : ℕ → Ω) :
    (joint W n).read ((WithLp.equiv 2 _).symm f) z = ∑ i, W.evaluate (f i) (z i) := rfl

theorem test : (joint W n).Test (record W a) (inject a) := by
  refine ⟨record_measurable W a,fun ℓ => ?_⟩
  have hp (i : Fin n) : ∀ᵐ z ∂ν₀, W.evaluate (probe (a i).lift (ℓ.comp (includeSlot a i))) (z i) =
      ℓ (includeSlot a i (record W a z i)) := by
    have hh := (Seed.projection P i.val).quasiMeasurePreserving.ae
      (scalar W (a i) (ℓ.comp (includeSlot a i)))
    change ∀ᵐ z ∂ν₀, W.evaluate (probe (a i).lift (ℓ.comp (includeSlot a i))) (z i) =
      (ℓ.comp (includeSlot a i)) ((a i).sample W (z i))
    exact hh
  filter_upwards [ae_all_iff.mpr hp] with z hz
  rw [dual,split a ℓ,read_coords]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact hz i

end Channel
end Critical.Tangent.Cylindrical

