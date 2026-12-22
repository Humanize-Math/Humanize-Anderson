import PaperAlignment.DampedTest
import Critical.AnnulusStill
import Critical.TransitFreezeEnergy

/-! The terminal inverse, with arbitrary positive damping and a fixed Hilbert input. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Scalar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarPinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {β σ : ℝ} (f : UnitTorusL2)

def pinned (s σ : ℝ) (f : UnitTorusL2) : Triple → ℝ := test f ∘ terminal s σ
def rate (β σ : ℝ) (f : UnitTorusL2) := ‖f‖^2 * ((σ⁻¹)^2*(8/β)^2)
def fee (β σ : ℝ) (f : UnitTorusL2) := ‖f‖^2 * Pin.fee β σ

variable (y : Contact Ω β) (ha : Screen.Near y.a β) (hb : β ≤ 1) (hs : 0 < σ)
include ha hb hs

theorem admissible (z : Ω) : 0 ≤ (entry f (terminal y.s σ (triple y z))).im := by
  rw [← (terminal_damp y z ha hb hs).2]
  exact upper f _ _ hs

theorem smooth (z : Ω) : ContDiffAt ℝ 1 (pinned y.s σ f) (triple y z) :=
  (test_smooth f (admissible f y ha hb hs z)).comp _ (terminal_smooth y z ha hb hs)

theorem lip (z z' : Ω) : dist (pinned y.s σ f (triple y z)) (pinned y.s σ f (triple y z')) ≤
    rate β σ f * dist (y.b.V z) (y.b.V z') := by
  refine (test_lip f (admissible f y ha hb hs z) (admissible f y ha hb hs z')).trans ?_
  rw [dist_eq_norm,dist_eq_norm,rate,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Annular.terminal_lip y ha hb hs z z') (sq_nonneg _)

theorem chain (z : Ω) (T : Triple) :
    ‖fderiv ℝ (pinned y.s σ f) (triple y z) T‖ ≤
      ‖f‖^2 * ‖fderiv ℝ (terminal y.s σ) (triple y z) T‖ := by
  have hc := (terminal_smooth y z ha hb hs).differentiableAt le_rfl
  have hu := admissible f y ha hb hs z
  have hd := (test_smooth f hu).differentiableAt le_rfl
  rw [pinned,fderiv_comp _ hd hc,ContinuousLinearMap.comp_apply]
  exact test_deriv f hu _

theorem cost (z : Ω) (U : Operator) :
    ‖fderiv ℝ (pinned y.s σ f) (triple y z) (0,0,U)‖ ≤ rate β σ f * ‖U‖ := by
  refine (chain f y ha hb hs z _).trans ?_
  rw [rate,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Annular.terminal_gradient y ha hb hs z U) (sq_nonneg _)

theorem estimate (z : Ω) (v : Trajectory.Body) (H D : Operator) :
    |fderiv ℝ (pinned y.s σ f) (triple y z) (jet v,H,D)| ≤
      fee β σ f * Real.sqrt (Gauge.Shot.energy (Gauge.Shot.warm_pos y.positive)
        (Gauge.Shot.sandwich y z v D)) := by
  rw [← Real.norm_eq_abs]
  refine (chain f y ha hb hs z _).trans ?_
  rw [Pin.physical_deriv y z ha hb v H D hs,fee,mul_assoc (‖f‖^2)]
  exact mul_le_mul_of_nonneg_left (Pin.controlled y z ha hb hs (Gauge.Shot.sandwich y z v D))
    (sq_nonneg _)

end Critical.Shield.Method.Vary.Lens.Scalar
