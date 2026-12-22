import Critical.SeedPrincipal
import Critical.FieldInsertions

/-! The two microscopic operators have exactly the same bounded
perturbation of their respective kinetic principal parts. The scalar
subtraction on the recorded point restores the resampled constant mode. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem physical {N L : ℝ} (p : Record.Point N L) (x : Ω × ℝ) (u : UnitTorusDomain) :
    Modes.shifted (p.sample φ W).A p.g x u = p.kinetic.D u +
      fixedMassPerturbation p.i.strength p.i.ε (p.c-1) (Resampling.field φ W p.i x)
        (u:UnitTorusL2) := by
  rw [p.physical,fixedMassPerturbation,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  exact add_sub_assoc _ _ _

theorem terminal (i : Cutoff) (c : ℝ) (x : Ω × ℝ) (u : UnitTorusDomain) :
    fixedMassOperator 1 i.strength i.ε (c-1) (Resampling.field φ W i x) u =
      free.D u + fixedMassPerturbation i.strength i.ε (c-1) (Resampling.field φ W i x)
        (u:UnitTorusL2) := by
  rw [free_eq]
  exact fixedMassOperator_eq_bare_add_bounded _ _ _ _ _ _

end Critical.Seed

