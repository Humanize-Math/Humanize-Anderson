import Critical.TransitArcLoopUnheat
import Critical.TransitArcLoopBudget


noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin PAM4D FixedMass MeasureTheory Modes
open Shield.Alarm.Mass (radiusTime pos)
set_option maxHeartbeats 450000
local notation "I" => PAM4D.Grid 4
variable {N σ s r t H : ℝ}

theorem Wide.initial_duo_price (hn : Wide N) (hs : 0 ≤ σ) :
    allowanceScale N * (1/Real.sqrt N) * duoScale N σ ≤ σ/Origin.root N^39 := by
  have hh : 0 < Origin.root N := by linarith only [hn.2.1]
  rw [duoScale]
  exact (mul_le_mul_of_nonneg_right hn.external.1
    (show 0 ≤ Origin.root N^10*σ by positivity)).trans_eq (by field_simp;ring)

theorem initial_budget (hh : 4000000000 ≤ H) (hσ : 0 ≤ σ) (hs : 0 ≤ s) :
    2*(2048*(s*(σ/H^39)) + 2*(8*s)*(σ/H^39)) + 2*(2*s)*(H^14*σ)*(1/H^99)
      ≤ s*σ/H^4/4 := by
  have hu : 1 ≤ H := by linarith only [hh]
  have hp := zero_lt_one.trans_le hu
  have ha : 2*(2*s)*(H^14*σ)*(1/H^99) ≤ 4*(s*(σ/H^39)) := by
    rw [show 2*(2*s)*(H^14*σ)*(1/H^99) = 4*(s*(σ/H^85)) by field_simp;ring]
    gcongr <;> first | assumption | norm_num
  have hc : 4*4132 ≤ H^35 :=
    le_trans (by linarith only [hh] : 4*4132 ≤ H) (le_self_pow₀ hu (by decide))
  have he : 4132*(s*(σ/H^39)) ≤ s*σ/H^4/4 := by
    rw [show (39:ℕ) = 4+35 by decide,pow_add,← div_div,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_div_assoc s σ]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ s*(σ/H^4) by positivity)]
  linarith only [he,ha]

theorem limit_first (hn : 0 < N) (hs : 0 ≤ σ) {X : ℂ} {l : I}
    (h : damping (radiusTime t) l * ‖X‖ ≤ radiusTime t*σ/Origin.root N^4/4) :
    ‖X‖ ≤ limitAt N (packet N σ) t t l/4 := by
  have hh : 0 < Origin.root N := by unfold Origin.root;positivity
  have ha : σ/Origin.root N^4 ≤ pairSize N (packet N σ) t t := by
    rw [pairSize,packet,sub_self,Real.exp_zero]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (show 0 ≤ 1/N by positivity)) (by positivity))
    field_simp
    ring
  rw [limitAt,div_right_comm,le_div_iff₀ (damping_pos _ _),mul_comm ‖X‖]
  refine h.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [mul_comm,mul_div_right_comm]
  exact mul_le_mul ha (warm_small (pos t).le l)
    (pos t).le (by unfold pairSize packet;positivity)

end Critical.Tangent.Cubic.Feed
