import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
set_option maxHeartbeats 420000

/-- A pointwise form of weighted interpolation. Only the small unweighted
difference and the two large moments enter the price. -/
theorem blend_values {a b d p q T : ℝ} (ha : 1 ≤ a) (hb : a^2 ≤ b)
    (hd : 0 ≤ d) (hm : b*d ≤ p+q) (ht : 0 < T) :
    (a*d)^8 ≤ T^6*d^2 + (2^16/T^8)*(p^16+q^16) := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hl : d ≤ a*d := le_mul_of_one_le_left hd ha
  have hu : a*d ≤ a*(a*d) := le_mul_of_one_le_left (hd.trans hl) ha
  rcases le_total (a*(a*d)) T with ht'|ht'
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hd' := hl.trans (hu.trans ht')
    calc
      _ = (a*(a*d))^4*d^2*d^2 := by ring
      _ ≤ T^4*T^2*d^2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (by positivity) ht' 4)
            (pow_le_pow_left₀ hd hd' 2) (sq_nonneg _) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h : a*(a*d) ≤ p+q := by
    rw [← mul_assoc,← sq]
    exact (mul_le_mul_of_nonneg_right hb hd).trans hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he : p+q ≤ 2*max p q := by linarith only [le_max_left p q,le_max_right p q]
  calc
    _ ≤ (2*max p q)^8*(2*max p q)^8 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (hu.trans (h.trans he)) 8)
        (pow_le_pow_left₀ ht.le (ht'.trans (h.trans he)) 8) (by positivity) (by positivity)
    _ = 2^16*(max p q)^16 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total p q with hpq|hqp
      · rw [max_eq_right hpq];exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hqp];exact le_add_of_nonneg_right (by positivity)

theorem blend_price {N r : ℝ} (hn : 2 ≤ N) (hr : 0 < r) :
    let T := N^16/r^2
    ((1/N^12)⁻¹)^8 * (T^6 * (1/N^100)^2 + (2^16/T^8) *
      ((N/r^3)^8/r^4 + (N/r^3)^8/r^4)) ≤ (1/r^3)^4 := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hN : 0 < N := zero_lt_one.trans_le hn'
  have hu : N^16 + 2^17 ≤ N^24 := by
    calc
      _ ≤ N^17 + N^17 := add_le_add (pow_le_pow_right₀ hn' (by decide))
        (pow_le_pow_left₀ (by norm_num) hn 17)
      _ = 2*N^17 := by ring
      _ ≤ N*N^17 := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = N^18 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn' (by decide)
  dsimp only
  calc
    _ = ((N^16 + 2^17)/N^24) * (1/r^3)^4 := by field_simp;ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hu)

end Critical.Shield.Method.Vary.Gauge.Room
