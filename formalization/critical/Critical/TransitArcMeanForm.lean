import Critical.TangentFlowSpaceCorrection
import Critical.TransitArcMeanSignal

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcMeanFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




def responseForm (a : Contact Z δ) (z : Z) (v : State) (D : Op) :=
  -(a.G z * (insertion a z v + D * a.G z))

theorem responseForm_apply (z : Z) (D : Op) (f : H) :
    responseForm a z v D f = -a.G z (kineticJet v (lift a z f) + D (a.G z f)) := by
  rw [responseForm,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  rfl

theorem recoil_response (z : Z) (D : Op) :
    recoil a (responseForm a z v D) = sandwich a z v D := by
  rw [recoil,responseForm,sandwich,Complex.ofReal_neg,neg_smul,smul_neg]

theorem corrected_response {z : Z} (hz : z ∈ E) (i k : I) :
    (correctedBands a E v M U c i k).tangent z =
      observable a i k (responseForm a z v (M z-(c:ℂ) • U z)) := by
  change (a.base^2/(shortAt a i*shortAt a k)) • ⟪e i,adjustedColumn a z E v M U c k⟫_ℂ =
    (a.base^2/(shortAt a i*shortAt a k)) • ⟪e i,recoil a
      (responseForm a z v (M z-(c:ℂ) • U z)) (e k)⟫_ℂ
  rw [adjustedColumn_safe _ _ _ _ _ _ _ _ hz,recoil_response]

theorem response_read {z : Z} (hz : z ∈ E) (i k : I) :
    (Cubic.readings a.a a.b.V v E M (-a.s) i k).tangent z =
      observable a i k (responseForm a z v (M z)) := by
  rw [moving_entry,movingColumn,Set.indicator_of_mem hz]
  change _ = (a.base^2/(shortAt a i*shortAt a k)) • ⟪e i,recoil a
    (responseForm a z v (M z)) (e k)⟫_ℂ
  rw [recoil_response]

theorem observable_real (D : Op) (k : I) :
    (observable a k k D).re =
      ((shortAt a k)⁻¹)^2*LinearFlow.Meter.entry (e k) D := by
  change ((a.base^2/(shortAt a k*shortAt a k)) • ⟪e k,recoil a D (e k)⟫_ℂ).re = _
  rw [recoil,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,LinearFlow.Meter.entry]
  have hb := a.base_pos
  have hs := short_pos a k
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
