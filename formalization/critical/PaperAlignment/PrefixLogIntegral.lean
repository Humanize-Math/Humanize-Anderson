import PaperAlignment.PrefixLogSeed

/-! The inhomogeneous term in the estimate of the mean can be taken
to be the inverse cutoff times a fixed logarithmic power. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open Alarm.Mass.Force Set Filter MeasureTheory
set_option maxHeartbeats 720000

variable {N R D C Ψ H o s y t M ρ : ℝ}


open Alarm.Mass.Force.Mean.LogBound

theorem log_charge {u b w : ℝ} (hn : 1 ≤ N) (hr : 0 < R) (hw : 0 ≤ Ψ)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : s ≤ y) (hu : 0 ≤ u) (ht : u ≤ tiny N^249)
    (he : u ≤ Ψ * growth N R o s) (hb : 0 ≤ b) (hb' : b ≤ D/N)
    (hf : w ≤ C/N*Real.exp (-(s-o)) + C*Mean.LogBound.budget N 1024 + C/N*(Ψ * growth N R o s)) :
    w + (b^2+b*u+(Real.exp s/Real.exp y)^2*u^2) ≤
      source N R (budget C D) Ψ (tiny N^249*(Ψ * growth N R o y)) (firstRate N) o y s := by
  have hp := zero_lt_one.trans_le hn
  have h₁ := growth_pos N R o s
  have h₂ := tiny_pos hp
  have h₀ := (inv_nonneg.mpr hp.le).trans (inv_rate hn)
  have hk : b^2 ≤ D^2/N*firstRate N := by
    refine (pow_le_pow_left₀ hb hb' 2).trans ?_
    rw [div_pow,sq N,← div_div,div_eq_mul_inv (D^2/N)]
    exact mul_le_mul_of_nonneg_left (inv_rate hn) (by positivity)
  have hl := mul_le_mul hb' he hu (by positivity)
  have ha := backward_charge hp hr hw hs hu ht he
  have hf' := hf.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (second_rate hn) hc)) le_rfl)
  clear hf
  rw [neg_sub] at hf'
  let U := budget C D
  have h₃ : C/N*Real.exp (o-s) ≤ U/N*Real.exp (o-s) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by unfold U budget; linarith [sq_nonneg D]) hp.le) (Real.exp_pos _).le
  have h₄ : (C+D^2)/N*firstRate N ≤ U/N*firstRate N :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hd) hp.le) (by positivity)
  have h₅ : (C+D)/N*(Ψ * growth N R o s) ≤ U/N*(Ψ * growth N R o s) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (le_add_of_nonneg_right (sq_nonneg D)) le_rfl) hp.le) (by positivity)
  unfold source
  change _ ≤ U/N*_ + U/N*_ + _
  rw [← mul_assoc C N⁻¹,← div_eq_mul_inv] at hf'
  rw [add_div,add_mul] at h₄ h₅
  rw [mul_add]
  linarith only [hf',hk,hl,ha,h₃,h₄,h₅]


theorem log_half_share {v : ℝ} (hn : 1 ≤ N) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hw : 0 ≤ Ψ) (hm : 0 ≤ M) (hy : o ≤ y) (hl : y-o ≤ M*N)
    (hs : 2*C*tiny N ≤ 1/2) (hv : v ≤ firstRate N +
      C * ∫ s in Ioc o y, source N (rate C D) D Ψ
        (tiny N^249*(Ψ * growth N (rate C D) o y)) (firstRate N) o y s) :
    v / growth N (rate C D) o y ≤ payment C D M * firstRate N + Ψ/2 := by
  have hp := zero_lt_one.trans_le hn
  have hr := rate_pos hc hd
  have ht := tiny_pos hp
  have h₀ := (inv_nonneg.mpr hp.le).trans (inv_rate hn)
  let E := growth N (rate C D) o y
  have he : 0 < E := growth_pos ..
  have hi := integral_source hp hr hd hw
    (show 0 ≤ tiny N^249*(Ψ*E) by positivity) h₀ hy hl
  have hk := hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hc))
  have h₁ := mul_le_mul_of_nonneg_right (rate_share hc hd) (mul_nonneg hw he.le)
  have h₂ := mul_le_mul_of_nonneg_right (small_share hc hn hs) (mul_nonneg hw he.le)
  have h₃ : C * (D/N) ≤ C * D * firstRate N := by
    rw [← mul_div_assoc,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_rate hn) (by positivity)
  have h₄ : payment C D M * firstRate N ≤ payment C D M * firstRate N * E :=
    le_mul_of_one_le_right (mul_nonneg (payment_pos hc hd hm).le (by positivity))
      (growth_one hp hr hy)
  rw [div_le_iff₀ he]
  unfold payment at h₄ ⊢
  dsimp only [E] at *
  linarith only [hk,h₁,h₂,h₃,h₄]

end Critical.Shield.Method.MeanPath
