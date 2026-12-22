import FixedMass.ScaleDifferentiation

/-! A short correction kernel approximates the local generator at
second order. This avoids dependence on directional derivatives of
the anisotropic heat kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.Diag
open FixedMass Set

set_option maxHeartbeats 480000

private theorem from_zero (f g : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt f (g t) t) (hn : ∀ t, 0 < t → 0 ≤ g t)
    {x : ℝ} (hx : 0 < x) : f 0 ≤ f x := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope' (f := f) hx
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
  have hh := hn t ht.1
  rw [← (hd t).deriv,he,slope_def_field,sub_zero] at hh
  rw [le_div_iff₀ hx,zero_mul] at hh
  exact sub_nonneg.mp hh

private theorem exp_lower {x : ℝ} (hx : 0 < x) :
    x + x^2/2 ≤ Real.exp x - 1 := by
  have he := from_zero (fun t => Real.exp t - (t+t^2/2))
    (fun t => Real.exp t-(t+1))
    (fun t => by
      convert (Real.hasDerivAt_exp t).sub ((hasDerivAt_id' t).add
        (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
      norm_num
      ring)
    (fun t _ => sub_nonneg.mpr (Real.add_one_le_exp _)) hx
  simp only [Real.exp_zero] at he
  linarith only [he]

private theorem exp_upper {x : ℝ} (hx : 0 < x) :
    0 ≤ (x-2)*(Real.exp x-1)+2*x := by
  have he := from_zero (fun t => (t-2)*Real.exp t+t+2)
    (fun t => (t-1)*Real.exp t+1)
    (fun t => by
      convert ((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
        (hasDerivAt_id' t)).add_const 2 using 1
      ring)
    (fun t _ => by
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
      dsimp only
      linarith only [hh]) hx
  simp only [Real.exp_zero] at he
  linarith only [he]

theorem symbol_error {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    |x - 2*t⁻¹ + 2*correctionSymbol t x| ≤ t*x^2 := by
  let y := t*x
  have hp : 0 < y := mul_pos ht hx
  have hs : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)
  have hh : 0 ≤ y^2-y+2 := by nlinarith only [sq_nonneg (y-1)]
  have he := mul_le_mul_of_nonneg_left (exp_lower hp) hh
  have hv : (y-2)*(Real.exp y-1)+2*y ≤ y^2*(Real.exp y-1) := by
    linarith only [he,show 0 ≤ y^3*(y+1) by positivity]
  have hw : |(y-2)*(Real.exp y-1)+2*y| ≤ y^2*(Real.exp y-1) := by
    rw [abs_of_nonneg (exp_upper hp)]
    exact hv
  change 0 < Real.exp (t*x) - 1 at hs
  rw [show x - 2*t⁻¹ + 2*correctionSymbol t x =
      ((y-2)*(Real.exp y-1)+2*y)/(t*(Real.exp y-1)) by
        unfold correctionSymbol y
        field_simp
        ring,abs_div,abs_of_pos (mul_pos ht hs),div_le_iff₀ (mul_pos ht hs)]
  exact hw.trans_eq (by unfold y; ring)

end Critical.Shield.Alarm.Diag
