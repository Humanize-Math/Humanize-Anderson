import Critical.MeanGrowth

/-! Payment of the mean and covariance terms by a common
integrable function. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open Alarm.Mass.Force Set Filter MeasureTheory
set_option maxHeartbeats 320000

variable {N R D C Ψ H o s y t M ρ : ℝ}


theorem inv_small (hn : 1 ≤ N) : N⁻¹ ≤ tiny N^505 := by
  have hp := zero_lt_one.trans_le hn
  rw [← tiny_512 hp]
  exact pow_le_pow_of_le_one (tiny_pos hp).le (tiny_small hn) (by decide)

theorem power_scale (hn : 0 < N) : tiny N^1017 = N⁻¹ * tiny N^505 := by
  rw [← tiny_512 hn,← pow_add]

theorem backward_charge {u : ℝ} (hn : 0 < N) (hr : 0 < R)
    (hw : 0 ≤ Ψ) (hs : s ≤ y) (hu : 0 ≤ u) (ht : u ≤ tiny N^249)
    (he : u ≤ Ψ * growth N R o s) :
    (Real.exp s/Real.exp y)^2*u^2 ≤
      Real.exp (s-y)*(tiny N^249*(Ψ * growth N R o y)) := by
  rw [← Real.exp_sub]
  refine mul_le_mul ?_ ?_ (sq_nonneg _) (Real.exp_pos _).le
  · rw [sq]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hs))
  rw [sq]
  exact mul_le_mul ht (he.trans (mul_le_mul_of_nonneg_left (growth_mono hn hr hs) hw))
    hu (hu.trans ht)

def budget (C D : ℝ) := C+D^2+D

theorem budget_nonneg (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 ≤ budget C D := by
  unfold budget
  positivity

theorem charge {u b w : ℝ} (hn : 1 ≤ N) (hr : 0 < R) (hw : 0 ≤ Ψ)
    (_hc : 0 ≤ C) (hd : 0 ≤ D) (hs : s ≤ y) (hu : 0 ≤ u) (ht : u ≤ tiny N^249)
    (he : u ≤ Ψ * growth N R o s) (hb : 0 ≤ b) (hb' : b ≤ D/N)
    (hf : w ≤ C/N*Real.exp (-(s-o)) + C*tiny N^1017 + C/N*(Ψ * growth N R o s)) :
    w + (b^2+b*u+(Real.exp s/Real.exp y)^2*u^2) ≤
      source N R (budget C D) Ψ (tiny N^249*(Ψ * growth N R o y)) (tiny N^505) o y s := by
  have hp := zero_lt_one.trans_le hn
  have h₁ := growth_pos N R o s
  have h₂ := tiny_pos hp
  have hk : b^2 ≤ D^2/N*tiny N^505 := by
    refine (pow_le_pow_left₀ hb hb' 2).trans ?_
    rw [div_pow,sq N,← div_div,div_eq_mul_inv (D^2/N)]
    exact mul_le_mul_of_nonneg_left (inv_small hn) (by positivity)
  have hl := mul_le_mul hb' he hu (by positivity)
  have ha := backward_charge hp hr hw hs hu ht he
  rw [neg_sub,power_scale hp] at hf
  let U := budget C D
  have h₃ : C/N*Real.exp (o-s) ≤ U/N*Real.exp (o-s) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by unfold U budget; linarith [sq_nonneg D]) hp.le) (Real.exp_pos _).le
  have h₄ : (C+D^2)/N*tiny N^505 ≤ U/N*tiny N^505 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hd) hp.le) (by positivity)
  have h₅ : (C+D)/N*(Ψ * growth N R o s) ≤ U/N*(Ψ * growth N R o s) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (le_add_of_nonneg_right (sq_nonneg D)) le_rfl) hp.le) (by positivity)
  unfold source
  change _ ≤ U/N*_ + U/N*_ + _
  rw [← mul_assoc C N⁻¹,← div_eq_mul_inv] at hf
  rw [add_div,add_mul] at h₄ h₅
  rw [mul_add]
  linarith only [hf,hk,hl,ha,h₃,h₄,h₅]

end Critical.Shield.Method.MeanPath
