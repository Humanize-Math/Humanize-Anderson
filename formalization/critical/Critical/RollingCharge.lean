import Critical.RadialComparePartial
import Critical.StripInward

/-! The terminal reading that defines the shooting function need
not be on the face used to start the movement. Reserve part of
the radial error for this discrepancy and the first switch. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

namespace Gauge
variable {μ ν a₀ a₁ d w : ℝ}

theorem one_charge (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ {L w : ℝ}, 0 < L → L ≤ 2*N →
      |2*Real.pi^2/w - L| ≤ L/8 → K*Real.exp (-c*N) ≤ w := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) c hc).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with N hn
  intro L w hp hl hw
  have hN : 0 < 2*N := hp.trans_le hl
  refine le_trans ?_ ((one_div_le_one_div_of_le hp hl).trans
    (Trajectory.StripChain.endpoint_lower hp (hw.trans (by linarith only [hp]))))
  rw [le_div_iff₀ hN]
  rw [Real.rpow_one] at hn
  linarith only [hn]

theorem first_error (hR : 240 ≤ R) (hw : 0 < w) (hd : d ∈ Ioc (0:ℝ) 1)
    (ht : |a₀-a₁| ≤ w) (ha : |a₁-d^2*ν| ≤ (R/2)/60*w)
    (he : |ν-μ| ≤ w) : |a₀-d^2*μ| ≤ R/60*w := by
  have hh : |d^2*ν-d^2*μ| ≤ w := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hd.1.le hd.2)).trans he
  refine (abs_sub_le _ a₁ _).trans ((add_le_add ht
    ((abs_sub_le _ (d^2*ν) _).trans (add_le_add ha hh))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hR hw.le]

end Gauge

end Critical.Shield.Method.Vary
