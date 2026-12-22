import Critical.TangentFlowSpaceHeating
import Critical.AlarmSlot
import Critical.PivotIntegrable

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (E : Set Z) (M U : Z → Op) (v : State) (c : ℝ)

open Critical.Shield.Alarm

def markedSource (x : UnitTorus) : H :=
  a.a.screened a.s a.a.D (physicalHeatDomain
    (show 0 < a.S/32 by have := a.positive; positivity) x)

theorem markedSource_eq {hQ : matrixCube Q (1/8)} (he : a.a = matrixHeat Q hQ)
    (hs : a.S = r^2) {ht : 0 < t} (ht' : t = a.S/32) (x : UnitTorus) :
    markedSource a x = Critical.Shield.Alarm.principal (matrixHeat Q hQ) (matrixKinetic Q hQ)
      r ht x := by
  subst t
  have hc : Screen.corr a.a a.S = a.a.L a.s := by
    rw [Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius a.a (Real.exp_pos _),Real.log_exp,neg_neg]
  rw [markedSource,RealAxis.HeatSymbol.screened_apply,Critical.Shield.Alarm.principal,
    Critical.Shield.Alarm.diagonal,matrixKinetic_eq_heat,← he,← hs,hc]

theorem hat_source (x : UnitTorus) :
    hat a.a a.positive hu (physicalHeatVector
      (show 0 < a.S/2/32 by have := a.positive; positivity) x) =
      (a.S:ℂ) • markedSource a x := by
  have hi : Function.Injective (a.a.shortGreen a.s) := by
    intro f g h
    have hu : (⟨a.a.shortGreen a.s f,a.frozen_free.inDomain _⟩ : UnitTorusDomain) =
        ⟨a.a.shortGreen a.s g,a.frozen_free.inDomain _⟩ := Subtype.ext h
    exact (a.frozen_free.apply_inverse f).symm.trans
      ((congrArg (a.a.screened a.s a.a.D) hu).trans (a.frozen_free.apply_inverse g))
  apply hi
  rw [hat_green_point,map_smul,markedSource,a.frozen_free.inverse_apply]
  rfl

/-- After evaluating a heat probe the artificial base factors cancel.
Both exterior vectors are screened responses to the same diagonal sources. -/
theorem adjusted_read (p : Ends) (z : Z) (hz : z ∈ E) :
    (adjustedProbe a hu E M U v c (Cubic.Warm.sample p)).tangent z =
      -⟪a.G z (markedSource a p.1),
        (insertion a z v + (M z-(c:ℂ) • U z)*a.G z) (markedSource a p.2)⟫_ℂ := by
  rw [adjustedProbe_safe _ _ _ _ _ _ _ _ hz]
  change physicalHeatSmoothedKernel (show 0 < a.S/2/32 by have := a.positive; positivity)
    (adapted a.a a.positive hu a.base
      (sandwich a z v (M z-(c:ℂ) • U z))) p = _
  rw [physicalHeatSmoothedKernel,adapted,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,hat_source,hat_source,
    sandwich,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,← green_symm,map_smul,map_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have h₀ := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  have h₁ := Complex.ofReal_ne_zero.mpr a.positive.ne'
  push_cast
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot

