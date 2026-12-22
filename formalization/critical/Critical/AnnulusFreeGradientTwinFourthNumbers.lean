import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
set_option maxHeartbeats 420000


/-- The factor c amplifies a small second-moment difference.
There is no amplification in the two eighth-moment terms. -/
theorem twin_fourth_numbers {a c d p q : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hd : 0 ≤ d) (hu : d ≤ p+q) :
    (a*(c*d))^4 ≤ c^8*d^2 + 2^8*((a^2*p)^8+(a^2*q)^8) := by
  have ha' := zero_lt_one.trans_le ha
  have hc' := zero_lt_one.trans_le hc
  rcases le_total (a^2*d) (c^2) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ = c^4*d^2*(a^2*d)^2 := by ring
      _ ≤ c^4*d^2*(c^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
      _ = _ := by ring
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h₀ : a*(c*d) ≤ (a^2*d)^2 := by
    have hg : c ≤ a^2*d := (by nlinarith only [hc] : c ≤ c^2).trans h
    calc
      _ = a*d*c := by ring
      _ ≤ a^2*d*(a^2*d) := mul_le_mul
        (mul_le_mul_of_nonneg_right (by nlinarith only [ha]) hd) hg hc'.le (by positivity)
      _ = _ := (sq _).symm
  have ht : a^2*d ≤ 2*max (a^2*p) (a^2*q) := by
    have he := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
    rw [mul_add] at he
    linarith only [he,le_max_left (a^2*p) (a^2*q),le_max_right (a^2*p) (a^2*q)]
  calc
    _ ≤ ((a^2*d)^2)^4 := pow_le_pow_left₀ (by positivity) h₀ _
    _ = (a^2*d)^8 := by ring
    _ ≤ (2*max (a^2*p) (a^2*q))^8 := pow_le_pow_left₀ (by positivity) ht _
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total (a^2*p) (a^2*q) with h'|h'
      · rw [max_eq_right h'];exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h'];exact le_add_of_nonneg_right (by positivity)

end Critical.Shield.Method.Vary.Gauge.Room
