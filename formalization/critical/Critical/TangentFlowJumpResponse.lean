import Critical.TangentFlowJumpSite

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Shield.Alarm.Mass
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance jumpResponseContactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem pushed_plane (z : Z) (j : I) (v : State) (M : Op) :
    Cubic.pushed a.a a.b.V (-a.s) v M z j =
      ((a.base^2/shortAt a j:ℝ):ℂ) • sandwich a z v M (e j) := by
  have he : a.G z - a.a.shortGreen a.s =
      a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  have he' (u : H) :
      Cubic.liftWave a.a (-a.s) (a.field z) (green a.a (radiusTime (-a.s)) u) =
      a.G z u := by
    conv_rhs => rw [sub_eq_iff_eq_add'.mp he]
    rw [Cubic.liftWave,a.green_eq,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply]
  have hv : Cubic.analytic a.a a.b.V (-a.s) z = a.field z := a.arc_field z
  have hp := a.base_pos
  have ht := short_pos a j
  rw [Cubic.pushed,Cubic.wave,hv,he',Cubic.drive,
    Cubic.gradient_action _ _ _ _ _ _ (flow_wave a z j),← flow_wave,map_neg,
    sandwich,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply]
  change _ = _ • _ • a.G z (kineticJet v (lift a z (e j)) + M (a.G z (e j)))
  rw [lift_plane,green_plane,map_smul,map_smul,← smul_add,map_smul,smul_smul,smul_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul]
  rw [show a.base^2/shortAt a j * (-(a.base^2)⁻¹) * shortAt a j = -1 by field_simp;ring]
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]

end Critical.Shield.Method.Vary.Gauge.Shot
