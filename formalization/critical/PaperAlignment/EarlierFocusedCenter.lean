import PaperAlignment.EarlierPanelRMS
import PaperAlignment.EarlierDriftAssign

/-! One fixed two-center energy pays for all moving probes, at an explicit displacement cost. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedCenterUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance earlierFocusedCenterVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces


attribute [local fun_prop] continuous_physicalHeatVector

variable {a : UnitTorus} {δ : ℝ}

theorem earlier_focus_leg (hk : 0 < κ) (hr : 0 < r) (hR : r ≤ R)
    (hu : dist a x ≤ δ*R) (u : UnitTorus) :
    Real.exp (taperLeg a r κ u)^2 ≤ Real.exp (κ*δ)^2*Real.exp (taperLeg x R κ u)^2 := by
  have hR' := hr.trans_le hR
  have hδ := nonneg_of_mul_nonneg_left (dist_nonneg.trans hu) hR'
  rw [←mul_pow]
  apply pow_le_pow_left₀ (Real.exp_pos _).le _ 2
  rw [←Real.exp_add,Real.exp_le_exp]
  change -(κ/r)*(2*dist u a/3) ≤ κ*δ + -(κ/R)*(2*dist u x/3)
  have he : dist u x/R ≤ dist u a/r + δ := by
    refine le_trans (div_le_div_of_nonneg_right
      ((dist_triangle u a x).trans (add_le_add le_rfl hu)) hR'.le) ?_
    rw [add_div,mul_div_cancel_right₀ _ hR'.ne']
    exact add_le_add (div_le_div_of_nonneg_left dist_nonneg hr hR) le_rfl
  rw [show -(κ/r)*(2*dist u a/3) = -(2/3)*(κ*(dist u a/r)) by ring,
      show -(κ/R)*(2*dist u x/3) = -(2/3)*(κ*(dist u x/R)) by ring]
  linarith only [mul_le_mul_of_nonneg_left he hk.le,mul_nonneg hk.le hδ]

def focusRms (ht : 0 < t) (T : Op) (σ : ℝ) (x : UnitTorus) (r κ : ℝ) :=
  tapered (ν₂) (earlierPairFee (x,x) r κ) (fun u => ‖Reading.report ht T u‖ / σ)

theorem earlier_focus_center (hk : 0 < κ) (hr : 0 < r) (hR : r ≤ R)
    (hu : dist a x ≤ δ*R) (ht : 0 < t) (T : Op) (σ : ℝ) :
    focusRms ht T σ a r κ ≤ Real.exp (2*κ*δ) * focusRms ht T σ x R κ := by
  let F (u : PT) := ‖Reading.report ht T u‖/σ
  have hF : Continuous F := by unfold F Reading.report physicalHeatSmoothedKernel;fun_prop
  let V (a : UnitTorus) (r : ℝ) (u : PT) := earlierPairFee (a,a) r κ u * ‖F u‖^2
  have hv (a : UnitTorus) (r : ℝ) : Integrable (V a r) (ν₂) := by
    have hc : Continuous (V a r) := by unfold V earlierPairFee;fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c := Real.exp (2*κ*δ)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  change Real.sqrt (∫ u, V a r u ∂ν₂) ≤ c * Real.sqrt (∫ u, V x R u ∂ν₂)
  rw [← Real.sqrt_sq hc,← Real.sqrt_mul (sq_nonneg c),←integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono (hv a r) ((hv x R).const_mul _) ?_)
  intro u
  change earlierPairFee (a,a) r κ u * ‖F u‖^2 ≤ c^2*(earlierPairFee (x,x) R κ u * ‖F u‖^2)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold earlierPairFee
  have he : c = Real.exp (κ*δ)^2 := by
    unfold c
    rw [sq,←Real.exp_add,show 2*κ*δ = κ*δ+κ*δ by ring]
  exact (mul_le_mul (earlier_focus_leg hk hr hR hu u.1) (earlier_focus_leg hk hr hR hu u.2)
    (sq_nonneg _) (by positivity)).trans_eq (by rw [he]; ring)

end Gauge.Board
end Critical.Shield.Method.Vary