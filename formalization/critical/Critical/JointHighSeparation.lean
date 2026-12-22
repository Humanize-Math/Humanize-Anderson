import Critical.JointHighBias

/-! Scale separation fixes the direction of the delayed comparison.
The terminal bias vanishes for each fixed shrinking radius, even
if the early cut is at the microscopic end. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Journey
variable (a : Journey v W φ L B J rates e K)

include a

theorem coupling_zero :
    Tendsto (fun n => coupling (v n).a.i.strength (v n).a.i.ε) atTop (𝓝 0) := by
  have ht := a.large.inv_tendsto_atTop.sqrt.const_mul (2*Real.pi)
  rw [Real.sqrt_zero,mul_zero] at ht
  refine squeeze_zero (fun n => div_nonneg (v n).a.i.coupling_pos.le (Real.sqrt_nonneg _))
    (fun n => ?_) ht
  change (v n).a.i.strength/Real.sqrt (v n).N ≤ 2*Real.pi*Real.sqrt (v n).N⁻¹
  rw [Real.sqrt_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (a.valid n).record.strength (Real.sqrt_nonneg _)

theorem bias_zero (hm : MovingProbes m) (j : ℕ) (f g : EuclideanRealL2) :
    Tendsto (fun n => (v n).bias P j f g) atTop (𝓝 0) := by
  have hp := a.coupling_zero.rpow_const (p := 63/32) (Or.inr (by norm_num))
  have hh := (hp.const_mul (‖f‖*‖g‖)).div (a.ratio j) (a.depth_pos j).ne'
  rw [Real.zero_rpow (by norm_num : (63:ℝ)/32 ≠ 0),mul_zero,zero_div] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun _ => abs_nonneg _)
    (fun n => ?_) hh)
  have ht : 0 < (v n).pastTime j := (v n).a.r.pos _
  exact (le_div_iff₀' (div_pos ht (Mass.pos _))).mpr
    ((a.valid n).bias_bound hm j (a.earlier n j) f g)

theorem fine_small :
    Tendsto (fun n => radiusTime (v n).fine/radiusTime (v n).x) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp a.large).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  refine ht.congr fun n => ?_
  rw [radiusTime,fine,fineTime_eq,mul_pow]
  exact (mul_div_cancel_right₀ _ (Mass.pos _).ne').symm

theorem earlier_index (j : ℕ) :
    ∀ᶠ n in atTop, (v n).index ≤ (v n).prev j := by
  filter_upwards [a.fine_small.eventually (gt_mem_nhds (half_pos (a.depth_pos j))),
    (a.ratio j).eventually (lt_mem_nhds (half_lt_self (a.depth_pos j))),
    a.large.eventually_ge_atTop 2] with n hn hh hN
  let b := v n
  have hf : radiusTime b.fine < b.pastTime j :=
    (div_lt_div_iff_of_pos_right (Mass.pos _)).mp (lt_trans hn hh)
  obtain ⟨s,hs⟩ := (a.valid n).cut hN
  rw [← hs]
  cases s with
  | initial _ => exact Nat.zero_le _
  | mesh k _ hl _ =>
    change k ≤ b.prev j
    by_contra! h
    have hh : b.date j ≤ b.fine := (b.a.r.logPoint_mono h).trans hl
    have ht : radiusTime (b.date j) ≤ radiusTime b.fine := by
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hh) _
    rw [date_time _ _ (a.earlier_mesh n j)] at ht
    exact (not_lt.mpr ht) hf

end Journey
end PointCut.Look
end Critical.Shield.Method
