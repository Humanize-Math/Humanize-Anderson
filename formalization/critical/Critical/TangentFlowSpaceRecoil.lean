import Critical.TangentFlowSpaceBalanced
import Critical.TangentFlowWarmContact

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance spaceRecoilFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (hu : a.S ≤ 1)

theorem hat_green (f : H) :
    a.a.shortGreen a.s (hat a.a a.positive hu f) =
      (a.S:ℂ) • torusFourierHeat (a.S/2/32)
        (by have := a.positive; positivity) f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [RealAxis.HeatSymbol.shortGreen,hat,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    torusFourierHeat_repr,leg_symbol]
  change (cutoffGreenSymbol a.S (a.a.ω i):ℂ)*((Cubic.Warm.factor a.a a.S i:ℂ)*_) = _
  rw [Cubic.Warm.factor,Complex.ofReal_mul,Complex.ofReal_div,← mul_assoc,← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (cutoffGreenSymbol_pos a.positive (a.a.pos i)).ne'),mul_assoc]

theorem hat_green_point (x : UnitTorus) :
    a.a.shortGreen a.s (hat a.a a.positive hu (physicalHeatVector
      (show 0 < a.S/2/32 by have := a.positive; positivity) x)) =
      (a.S:ℂ) • physicalHeatVector (show 0 < a.S/32 by have := a.positive; positivity) x := by
  have ht : 0 < a.S/2/32 := by have := a.positive; positivity
  rw [hat_green,physicalHeatVector_add ht ht]
  congr 2
  ring

/-- Linear map from the screened resolvent to the exterior heat slots, shared by
    the ordinary readings and the correction along the noise transport. -/
def adaptation : Op →L[ℂ] Fiber where
  toFun T := Cubic.Warm.smoothing (show 0 < a.S/2/32 by have := a.positive; positivity)
    (Cubic.Warm.adapted a.a a.positive hu a.base (recoil a T))
  map_add' X Y := by
    simp only [recoil,adapted,smul_add,mul_add,add_mul,map_add]
  map_smul' t X := by
    simp only [recoil,adapted,RingHom.id_apply,mul_smul_comm,smul_mul_assoc,map_smul]
    rw [smul_comm (t:ℂ),smul_comm (t:ℂ)]
  cont := by unfold recoil adapted; fun_prop

theorem adapted_value (z : Z) :
    adaptation a hu (a.G z - a.a.shortGreen a.s) =
      Cubic.Warm.smoothing (show 0 < a.S/32 by have := a.positive; positivity) (a.field z) := by
  have he : a.G z - a.a.shortGreen a.s =
      a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  rw [he]
  ext1 p
  change physicalHeatSmoothedKernel (show 0 < a.S/2/32 by have := a.positive; positivity)
       (Cubic.Warm.adapted a.a a.positive hu a.base
         (recoil a (a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s))) p =
    physicalHeatSmoothedKernel (show 0 < a.S/32 by have := a.positive; positivity) (a.field z) p
  simp only [physicalHeatSmoothedKernel,adapted,recoil,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    ← a.a.sym_short,hat_green_point,map_smul,inner_smul_left,Complex.conj_ofReal]
  have h₀ := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  have h₁ := Complex.ofReal_ne_zero.mpr a.positive.ne'
  push_cast
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
