import Critical.OrdinaryGrowth

/-! The normalized source has two small contributions from the unknown envelope. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open Alarm.Mass.Force Set Filter MeasureTheory
set_option maxHeartbeats 320000

variable {N R D C Ψ H o s y t M ρ : ℝ}

def orderPayment (C D M U : ℝ) := U+C*(2*D+D*M)

theorem order_charge {u b w : ℝ} (hn : 1 ≤ N) (hr : 0 < R) (hw : 0 ≤ Ψ)
    (_hc : 0 ≤ C) (hd : 0 ≤ D) (hs : s ≤ y) (hu : 0 ≤ u) (ht : u ≤ tiny N^249)
    (he : u ≤ Ψ * growth N R o s) (hb : 0 ≤ b) (hb' : b ≤ D/N)
    (hf : w ≤ C/N*Real.exp (-(s-o)/2) + C*tiny N^1024 + C/N*(Ψ * growth N R o s)) :
    w + (b^2+b*u+(Real.exp s/Real.exp y)^2*u^2) ≤
      sourceHalf N R (budget C D) Ψ (tiny N^249*(Ψ * growth N R o y)) (N⁻¹) o y s := by
  have hp := zero_lt_one.trans_le hn
  have h₁ := growth_pos N R o s
  have hk : b^2 ≤ D^2/N*N⁻¹ := by
    refine (pow_le_pow_left₀ hb hb' 2).trans ?_
    rw [div_pow,sq N,← div_div,div_eq_mul_inv (D^2/N)]
  have hl := mul_le_mul hb' he hu (by positivity)
  have ha := backward_charge hp hr hw hs hu ht he
  rw [neg_sub,show tiny N^1024 = N⁻¹ * N⁻¹ by rw [← tiny_512 hp,← pow_add]] at hf
  let U := budget C D
  have h₃ : C/N*Real.exp ((o-s)/2) ≤ U/N*Real.exp ((o-s)/2) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by unfold U budget; linarith [sq_nonneg D]) hp.le) (Real.exp_pos _).le
  have h₄ : (C+D^2)/N*N⁻¹ ≤ U/N*N⁻¹ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hd) hp.le) (by positivity)
  have h₅ : (C+D)/N*(Ψ * growth N R o s) ≤ U/N*(Ψ * growth N R o s) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (le_add_of_nonneg_right (sq_nonneg D)) le_rfl) hp.le) (by positivity)
  unfold sourceHalf
  change _ ≤ U/N*_ + U/N*_ + _
  rw [← mul_assoc C N⁻¹,← div_eq_mul_inv C N] at hf
  rw [add_div,add_mul] at h₄ h₅
  rw [mul_add]
  linarith only [hf,hk,hl,ha,h₃,h₄,h₅]


theorem order_share {v U : ℝ} (hU : 0 ≤ U) (hn : 1 ≤ N) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hw : 0 ≤ Ψ) (hm : 0 ≤ M) (hy : o ≤ y) (hl : y-o ≤ M*N)
    (hs : 2*C*tiny N ≤ 1/2) (hv : v ≤ U*N⁻¹ +
      C * ∫ s in Ioc o y, sourceHalf N (rate C D) D Ψ
        (tiny N^249*(Ψ * growth N (rate C D) o y)) (N⁻¹) o y s) :
    v / growth N (rate C D) o y ≤ orderPayment C D M U * N⁻¹ + Ψ/2 := by
  have hp := zero_lt_one.trans_le hn
  have hr := rate_pos hc hd
  have ht := tiny_pos hp
  let E := growth N (rate C D) o y
  have he : 0 < E := growth_pos ..
  have hi := integral_sourceHalf hp hr hd hw
    (show 0 ≤ tiny N^249*(Ψ*E) by positivity) (inv_nonneg.mpr hp.le) hy hl
  have hk := hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hc))
  have h₁ := mul_le_mul_of_nonneg_right (rate_share hc hd) (mul_nonneg hw he.le)
  have h₂ := mul_le_mul_of_nonneg_right (small_share hc hn hs) (mul_nonneg hw he.le)
  have h₃ : 2*C * (D/N) = 2*C * D * N⁻¹ := by ring
  have h₄ : orderPayment C D M U * N⁻¹ ≤ orderPayment C D M U * N⁻¹ * E :=
    le_mul_of_one_le_right (mul_nonneg (by unfold orderPayment; positivity) (by positivity))
      (growth_one hp hr hy)
  rw [div_le_iff₀ he]
  unfold orderPayment at h₄ ⊢
  dsimp only [E] at *
  linarith only [hk,h₁,h₂,h₃,h₄]


end Critical.Shield.Method.MeanPath
