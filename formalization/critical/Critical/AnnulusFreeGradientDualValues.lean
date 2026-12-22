import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
set_option maxHeartbeats 420000

private theorem pair_young {d p q L : ℝ} (hL : 0 < L) :
    d*(p+q) ≤ L*d^2 + 1/L*(p^2+q^2) := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hL]
  nlinarith only [sq_nonneg (L*d-p),sq_nonneg (L*d-q),sq_nonneg p,sq_nonneg q]

theorem dual_values {a b d p q T L : ℝ} (ha : 0 ≤ a) (hb : a^14 ≤ b)
    (hd : 0 ≤ d) (hm : d ≤ p+q) (ht : 0 < T) (hL : 0 < L) :
    (a*d)^8 ≤ T^6*(L*d^2 + 1/L*((b*p)^2+(b*q)^2)) +
      (2^16/T^8)*(p^16+q^16) := by
  rcases le_total d (a*T) with ht'|ht'
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h : a^14*d ≤ b*p+b*q := by
      rw [← mul_add]
      exact mul_le_mul hb hm hd ((pow_nonneg ha _).trans hb)
    calc
      _ = a^8*d^2*d^6 := by ring
      _ ≤ a^8*d^2*(a*T)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd ht' 6) (by positivity)
      _ = T^6*(d*(a^14*d)) := by ring
      _ ≤ T^6*(d*(b*p+b*q)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h hd) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pair_young hL) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he : p+q ≤ 2*max p q := by linarith only [le_max_left p q,le_max_right p q]
  calc
    _ = (a*T)^8*d^8 := by ring
    _ ≤ (2*max p q)^8*(2*max p q)^8 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (ht'.trans (hm.trans he)) 8)
        (pow_le_pow_left₀ hd (hm.trans he) 8) (by positivity) (by positivity)
    _ = 2^16*(max p q)^16 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total p q with hpq|hqp
      · rw [max_eq_right hpq];exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hqp];exact le_add_of_nonneg_right (by positivity)

theorem dual_price {N : ℝ} (hn : 2 ≤ N) :
    N^220*(1/N^220)^2 + 1/N^220*(N^2+N^2) ≤ (1/N^100)^2 := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hN := zero_lt_one.trans_le hn'
  have hu : 1 + (N^2+N^2) ≤ N^20 := by
    calc
      _ ≤ 3*N^2 := by linarith only [one_le_pow₀ hn' (n:=2)]
      _ ≤ N^18*N^2 := mul_le_mul_of_nonneg_right
        ((by norm_num : (3:ℝ) ≤ 2^18).trans (pow_le_pow_left₀ (by norm_num) hn 18)) (by positivity)
      _ = _ := by ring
  calc
    _ = 1/N^220*(1 + (N^2+N^2)) := by field_simp;ring
    _ ≤ 1/N^220*N^20 := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp;ring

end Critical.Shield.Method.Vary.Gauge.Room
