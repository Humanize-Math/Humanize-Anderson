import Critical.TransitArcLoopBudget
import Critical.TransitArcLoopAge

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin PAM4D FixedMass MeasureTheory Modes
open Shield.Alarm.Mass (radiusTime pos)
set_option maxHeartbeats 450000
local notation "I" => PAM4D.Grid 4
variable {N σ s r t H u : ℝ}

theorem scalar_turn (hh : 4000000000 ≤ H) (hσ : 0 < σ) (hs : 0 < s) (hu : 0 ≤ u) :
    4128*(s*(1/(H^100)^9*σ)) +
      (2*(2*s)*(H^14*σ)*(1/(H^100)^9) + 2*(2*s)*(512*u)*(1/H^99)) ≤
    (σ/H^104*s)*(1/(H^100)^2 + H^6/σ*u) := by
  have ha : 1 ≤ H := by linarith only [hh]
  have hp := zero_lt_one.trans_le ha
  have h₀ : 4128 + 4*H^14 ≤ H^596 := by
    have hx : 4132 ≤ H^582 :=
      le_trans (by linarith only [hh] : 4132 ≤ H) (le_self_pow₀ ha (by decide))
    rw [show (596:ℕ) = 582+14 from rfl,pow_add]
    linarith only [one_le_pow₀ (n:=14) ha,
      mul_le_mul_of_nonneg_right hx (show 0 ≤ H^14 by positivity)]
  have he : 4128*(s*(1/(H^100)^9*σ)) + 2*(2*s)*(H^14*σ)*(1/(H^100)^9) ≤
      (σ/H^104*s)*(1/(H^100)^2) := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h₀
      (show 0 ≤ s*σ/H^900 by positivity)).trans_eq ?_)
    · ring
    field_simp
    ring
  have hf : 2*(2*s)*(512*u)*(1/H^99) ≤ (σ/H^104*s)*(H^6/σ*u) := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
      (show 2048 ≤ H by linarith only [hh]) (show 0 ≤ s*u/H^99 by positivity)).trans_eq ?_)
    · ring
    field_simp
    ring
  rw [← add_assoc,mul_add]
  exact add_le_add he hf

theorem turn_sum_price (hn : Wide N) (hs : 0 < σ) {K U : ℝ} (hk : K ≤ N^2/8)
    (hu : U ≤ σ/N) :
    K*(1/N^2) + Origin.root N^6/σ*U ≤ 1/4 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ Origin.root N := by linarith only [hn.2.1]
  have hh₀ := zero_lt_one.trans_le hh
  have he : 8*Origin.root N^6 ≤ N := by
    refine le_trans ?_ (hundred hp).le
    rw [show (100:ℕ) = 94+6 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith only [hn.2.1] : 8 ≤ Origin.root N)
        (le_self_pow₀ (n:=94) hh (by decide))) (show 0 ≤ Origin.root N^6 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1/N^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ Origin.root N^6/σ by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  rw [show N^2/8*(1/N^2) = 1/8 by field_simp;ring,
    show Origin.root N^6/σ*(σ/N) = Origin.root N^6/N by field_simp]
  linarith only [(div_le_iff₀ hp).mpr
    (by linarith only [he] : Origin.root N^6 ≤ 1/8*N)]

end Critical.Tangent.Cubic.Feed
