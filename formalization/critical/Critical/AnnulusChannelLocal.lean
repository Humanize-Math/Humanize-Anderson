import Critical.AnnulusChannelTest
import Critical.AnnulusMirror

/-! Localized samples of the true recorded tape. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem square_sample (d : Channel) : MemLp (d.sample W) 2 (P : Measure Ω) := by
  let b := sampleNoise W d.φ d.pos
  have hi := realSample_two W d.φ d.pos
  refine hi.of_le (d.measured W).aestronglyMeasurable ?_
  filter_upwards [b.restricted_value hi] with z hz
  change ‖(d.sample W z).val‖ ≤ _
  exact (congrArg norm hz).le

theorem square_record (a : Fin n → Channel) : MemLp (record W a) 2 ν₀ := by
  have hi (i : Fin n) : Integrable (fun z => ‖record W a z i‖^2) ν₀ := by
    have hh := square_sample W (a i)
    have he := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
    exact ((Seed.projection P i).integrable_comp he.aestronglyMeasurable).mpr he
  have hm := (record_measurable W a).aestronglyMeasurable (μ:=ν₀)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (integrable_finset_sum Finset.univ (fun i _ => hi i)).mono' (hm.norm.pow 2) ?_
  filter_upwards with z
  let R := ∑ i, ‖record W a z i‖^2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖record W a z‖^2 ≤ R
  rw [← Real.le_sqrt (norm_nonneg _) hR]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).mpr
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hR]
  exact Finset.single_le_sum (f:=fun i => ‖record W a z i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem localized (a : Fin n → Channel) (k : RealTorusL2 →ₗᵢ[ℝ] Directions n) :
    ∃ V : (ℕ → Ω) → Bundle a, MemLp V 2 ν₀ ∧ (joint W n).Test V
      (((inject a).comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint) :=
  (test W a).localize (square_record W a) k

end Channel
end Critical.Tangent.Cylindrical

