import Critical.AnnulusRawMoments
import Critical.AnnulusAvgMoments

/-! Averaging the clipped local readings preserves every positive integral moment. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularCellMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusCellMomentsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusCellMomentsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
    {ρ : Measure Γ} [IsProbabilityMeasure ρ] {M : ℝ}


namespace Stencil

variable {W} {d : Stencil Γ I n A} [StandardBorelSpace Ω] [Nonempty Ω]


theorem average_moment (d : Stencil Γ I n A) (v : Observations W a Γ I A)
    (hb : ∀ i t x, |v.G i t x| ≤ M) (hm : 0 ≤ M) {k : ℕ} (hk : k ≠ 0) :
    MemLp ((d.condition v).motion.average ρ) k ν₀ := by
  have he (i : I) (t : Γ) (f : (ℕ → Ω) → Bundle a) :
      ‖∫ z, v.G i t (f z) ∂ν₀‖ ≤ M := by
    refine (norm_integral_le_of_norm_le_const (C:=M) (.of_forall fun z => ?_)).trans ?_
    · simpa only [Real.norm_eq_abs] using hb i t (f z)
    · simp [Measure.real]
  refine Motion.average_moment hk ((d.condition v).raw_moment (M:=M+M) ?_
    (add_nonneg hm hm) k)
  intro i t x
  change |(∫ z, v.G i t (x + (record W a z - localField W a (d.region i t) z)) ∂ν₀)
    - ∫ z, v.G i t (record W a z) ∂ν₀| ≤ _
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (he i t _) (he i t _))

end Stencil
end Channel
end Critical.Tangent.Cylindrical

