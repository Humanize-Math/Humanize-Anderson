import Critical.MeanCharge

/-! Division by the growing exponential leaves a coefficient
at most one half in front of the weighted supremum. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open Alarm.Mass.Force Set Filter MeasureTheory
set_option maxHeartbeats 320000

variable {N R D C Ψ H o s y t M ρ : ℝ}


def rate (C D : ℝ) := 4*C*D+1

def payment (C D M : ℝ) := 1+C*(D+D*M)

theorem rate_pos (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 < rate C D := by
  unfold rate
  positivity

theorem payment_pos (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) :
    0 < payment C D M := by unfold payment; positivity

theorem rate_share (hc : 0 ≤ C) (hd : 0 ≤ D) :
    C*(D/rate C D) ≤ 1/4 := by
  rw [← mul_div_assoc,div_le_div_iff₀ (rate_pos hc hd) (by norm_num)]
  unfold rate
  linarith

theorem small_share (hc : 0 ≤ C) (hn : 1 ≤ N) (hs : 2*C*tiny N ≤ 1/2) :
    C * tiny N^249 ≤ 1/4 := by
  have hp := zero_lt_one.trans_le hn
  have h : tiny N^249 ≤ tiny N := by
    simpa only [pow_one] using pow_le_pow_of_le_one (tiny_pos hp).le (tiny_small hn)
      (by decide : (1:ℕ) ≤ 249)
  linarith only [hs,mul_le_mul_of_nonneg_left h hc]

theorem half_share {v : ℝ} (hn : 1 ≤ N) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hw : 0 ≤ Ψ) (hm : 0 ≤ M) (hy : o ≤ y) (hl : y-o ≤ M*N)
    (hs : 2*C*tiny N ≤ 1/2) (hv : v ≤ tiny N^505 +
      C * ∫ s in Ioc o y, source N (rate C D) D Ψ
        (tiny N^249*(Ψ * growth N (rate C D) o y)) (tiny N^505) o y s) :
    v / growth N (rate C D) o y ≤ payment C D M * tiny N^505 + Ψ/2 := by
  have hp := zero_lt_one.trans_le hn
  have hr := rate_pos hc hd
  have ht := tiny_pos hp
  let E := growth N (rate C D) o y
  have he : 0 < E := growth_pos ..
  have hi := integral_source hp hr hd hw
    (show 0 ≤ tiny N^249*(Ψ*E) by positivity) (pow_nonneg ht.le 505) hy hl
  have hk := hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hc))
  have h₁ := mul_le_mul_of_nonneg_right (rate_share hc hd) (mul_nonneg hw he.le)
  have h₂ := mul_le_mul_of_nonneg_right (small_share hc hn hs) (mul_nonneg hw he.le)
  have h₃ : C * (D/N) ≤ C * D * tiny N^505 := by
    rw [← mul_div_assoc,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_small hn) (by positivity)
  have h₄ : payment C D M * tiny N^505 ≤ payment C D M * tiny N^505 * E :=
    le_mul_of_one_le_right (mul_nonneg (payment_pos hc hd hm).le (by positivity))
      (growth_one hp hr hy)
  rw [div_le_iff₀ he]
  unfold payment at h₄ ⊢
  dsimp only [E] at *
  linarith only [hk,h₁,h₂,h₃,h₄]

end Critical.Shield.Method.MeanPath
