import Critical.MaskKinetic
import Critical.SeedField

/-! The initial clipped potential in the physical run is an actual
multiplication operator. It therefore pays no partition cost. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (B : ℝ) (i : Cutoff) (c : ℝ)

theorem seed_commutes (d : Kinetic) (x : Ω × ℝ) (χ : C(UnitTorus, ℂ)) (v : UnitTorusL2) :
    (Seed.sample φ W B i c d).V x (torusMultiplication χ v) =
      torusMultiplication χ ((Seed.sample φ W B i c d).V x v) := by
  let V := clampedPotential B i.strength i.ε (Resampling.field φ W i x) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
  have he : torusMultiplication V * torusMultiplication χ =
      torusMultiplication χ * torusMultiplication V := by
    rw [torusMultiplication_mul_eq,torusMultiplication_mul_eq,mul_comm V χ]
  rw [Seed.potential,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun he v)

theorem Partition.kinetic_seed {w C : ℝ} (p : Partition w C)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (x : Ω × ℝ) (f : UnitTorusDomain) :
    let d := Seed.sample φ W B i c (matrixKinetic G hG)
    (∑ j, Screen.form (d.A x) (p.localize j f)) - Screen.form (d.A x) f ≤
      6*(C/w^2)*Screen.mass f :=
  p.kinetic_sample _ x hG rfl (fun j => seed_commutes φ W B i c _ x (p.χ j)) f

end Critical.Shield

