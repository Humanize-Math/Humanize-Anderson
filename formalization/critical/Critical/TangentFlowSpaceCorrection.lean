import Critical.TangentFlowSpaceCompensated
import Critical.TangentFlowWarmPlanes

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance spaceCorrectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (z : Z) (E : Set Z) (v : State) (M : Z → Op)



variable (U : Z → Op) (c : ℝ)

/-- The noise correction is integrated on the complete probability space.
    Its value off the safe set must be retained for Gaussian cancellation. -/
def recoil (T : Op) : Op := (((a.base^2)⁻¹:ℝ):ℂ) • T

def adjustedColumn (k : I) := movingColumn a z E v M k -
  (c:ℂ) • (recoil a (MotionData.sandwich (a.G z) (U z)) (e k))

theorem adjustedColumn_safe (k : I) (hz : z ∈ E) :
    adjustedColumn a z E v M U c k =
      sandwich a z v (M z - (c:ℂ) • U z) (e k) := by
  rw [adjustedColumn,movingColumn,Set.indicator_of_mem hz]
  change _ - (c:ℂ) • (recoil a (-(a.G z*U z*a.G z)) (e k)) = _
  rw [sandwich,sandwich,recoil]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,map_add,map_sub,map_smul,Complex.ofReal_neg,neg_smul,
    smul_neg,smul_add,smul_sub]
  rw [smul_comm (c:ℂ) (((a.base^2)⁻¹:ℝ):ℂ)]
  abel

def correctedBands : Channels Z := fun i k =>
  ⟨(Cubic.readings a.a a.b.V v E M (-a.s) i k).value,
    fun z => (a.base^2/(shortAt a i*shortAt a k)) •
      ⟪e i,adjustedColumn a z E v M U c k⟫_ℂ⟩

def observable (i k : I) : Op →L[ℝ] ℂ where
  toFun T := (a.base^2/(shortAt a i*shortAt a k)) • ⟪e i,recoil a T (e k)⟫_ℂ
  map_add' X Y := by simp only [recoil,smul_add,ContinuousLinearMap.add_apply,inner_add_right]
  map_smul' t X := by
    simp only [recoil,ContinuousLinearMap.smul_apply,RingHom.id_apply]
    rw [← Complex.coe_smul t (X (e k))]
    simp only [inner_smul_right,Complex.real_smul]
    ring
  cont := by unfold recoil;fun_prop

theorem band_value (i k : I) :
    ⟪e i,a.field z (e k)⟫_ℂ =
      observable a i k (a.G z) + -observable a i k (a.a.shortGreen a.s) := by
  rw [← sub_eq_add_neg,← map_sub,ordinary_entry]
  rfl

theorem band_tangent (i k : I) :
    (Cubic.readings a.a a.b.V v E M (-a.s) i k).tangent z -
      (correctedBands a E v M U c i k).tangent z =
        (c:ℂ)*observable a i k (MotionData.sandwich (a.G z) (U z)) := by
  rw [moving_entry]
  change (a.base^2/(shortAt a i*shortAt a k)) • ⟪e i,movingColumn a z E v M k⟫_ℂ -
      (a.base^2/(shortAt a i*shortAt a k)) • ⟪e i,adjustedColumn a z E v M U c k⟫_ℂ =
    (c:ℂ)* ((a.base^2/(shortAt a i*shortAt a k)) •
      ⟪e i,recoil a (MotionData.sandwich (a.G z) (U z)) (e k)⟫_ℂ)
  simp only [adjustedColumn,inner_sub_right,inner_smul_right,Complex.real_smul]
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
