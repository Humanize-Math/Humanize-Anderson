import Critical.AlarmTiltCompare
import Critical.TransitChord

/-! Margins for unit shifts of the bare mass. They come from the
cutoff corridor, including at a non-dyadic original cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass
set_option maxHeartbeats 230000

theorem unit_margin {J L : ℝ} (hj : 1 ≤ J) (hl : 2 ≤ L) :
    ∀ᶠ N in atTop, ∀ p : Record.Point N L,
      |p.c-1| < (J-1)*p.g^2/p.i.ε^2 →
      |p.c|+1 ≤ L*Real.exp (2*N) ∧
        ∀ x : ℝ, |x-p.c| ≤ 1 → |x-1| < J*p.g^2/p.i.ε^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (J*(2*Real.pi)^2)] with N hn hj'
  intro p h
  have hp := zero_lt_one.trans_le hn
  have he := Real.add_one_le_exp (2*N)
  have he' : N ≤ Real.exp (2*N) := by linarith only [hn,he]
  have hi : p.g^2 ≤ (2*Real.pi)^2/N := by
    change (p.i.strength / Real.sqrt p.i.length)^2 ≤ _
    rw [div_pow,p.size.length,Real.sq_sqrt hp.le]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ p.i.coupling_pos.le p.size.strength _) hp.le
  have hu : J*p.g^2 ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hj)).trans
    rw [← mul_div_assoc]
    exact div_le_one_of_le₀ hj' hp.le
  have hd : 1 ≤ p.g^2 * Real.exp (2*N) :=
    (inv_mul_cancel₀ hp.ne').symm.le.trans (mul_le_mul (inv_le_pair p.size) he' hp.le
      (sq_nonneg _))
  rw [← mul_one_div,Seed.inv_sq,p.size.length] at h
  constructor
  · have hh : (J-1)*p.g^2 ≤ 1 := (mul_le_mul_of_nonneg_right
      (sub_le_self J zero_le_one) (sq_nonneg _)).trans hu
    have hc := abs_sub_le p.c 1 0
    rw [sub_zero,sub_zero,abs_one] at hc
    exact le_trans (by linarith only [hn,h,he,hc,
      mul_le_mul_of_nonneg_right hh (Real.exp_pos (2*N)).le] : |p.c|+1 ≤ 2*Real.exp (2*N))
      (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le)
  intro x hx
  rw [← mul_one_div,Seed.inv_sq,p.size.length]
  linarith only [h,hd,abs_sub_le x p.c 1,hx]

end Critical.Shield.Method.Half
