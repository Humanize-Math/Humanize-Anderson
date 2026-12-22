import Critical.AnnulusBallFee

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Filter
set_option maxHeartbeats 260000

/-- The probability exponent for one disclosed ball can tend to zero.
Its product with the scale only has to dominate a fixed logarithmic cost. -/
def greenRate (D : ℕ) (A : ℝ) : ℝ := (1+128*((D+36:ℕ):ℝ)*Real.log A)/A

theorem green_rate_zero (D : ℕ) : Tendsto (greenRate D) atTop (nhds 0) := by
  have hl : Tendsto (fun A : ℝ => Real.log A / A) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  unfold greenRate
  have hu := (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop (tendsto_id (α:=ℝ))).add
    (hl.const_mul (128*((D+36:ℕ):ℝ)))
  simpa only [greenRate,add_div,id_eq,mul_div_assoc,mul_zero,zero_add] using hu

theorem green_fee (D : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ {H c : ℝ}, 0 ≤ H →
      7^4 * (fee 128 A (greenRate D A) (256*(c+2)) (A^D*H) (Real.exp (c*A)*H)
        + (A^36)⁻¹*H) ≤ (A^32)⁻¹*H := by
  have hs := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(36:ℕ)) 1
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hk₀ := green_rate_zero D
  filter_upwards [hs,hk₀.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (10:ℝ)] with A he hk h₀
  intro H c hH
  let k := greenRate D A
  have hi : 0 < A := by linarith only [h₀]
  have h₁ : (2*Real.exp (-k*A))^(1/(128:ℝ)) ≤ (A^(D+36))⁻¹ := by
    refine (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by
        linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 1/128)).trans ?_
    have hka : k*A = 1+128*((D+36:ℕ):ℝ)*Real.log A := div_mul_cancel₀ _ hi.ne'
    rw [←Real.exp_add,←Real.exp_mul,neg_mul,hka,
      show (1 + -(1+128*((D+36:ℕ):ℝ)*Real.log A))*(1/128) =
        -(((D+36:ℕ):ℝ)*Real.log A) by ring,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hi]
  have h₂ : (Real.exp (-(256*(c+2))*A)/Real.exp (-k*A))^(1/(2*(128:ℝ))) *
      Real.exp (c*A) ≤ Real.exp (-A) := by
    rw [←Real.exp_sub,←Real.exp_mul,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right (show k ≤ 1 from hk) hi.le,hi])
  have h₃ : (2*Real.exp (-k*A))^(1/(128:ℝ)) * A^D ≤ (A^36)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ A^D)).trans_eq ?_
    rw [pow_add,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  have h₄ : Real.exp (-A) ≤ (A^36)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity),mul_comm]
    simpa only [Real.rpow_natCast,neg_one_mul] using he
  unfold fee
  rw [Nat.cast_ofNat,←mul_assoc _ (A^D),←mul_assoc _ (Real.exp (c*A))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h₃ hH) (mul_le_mul_of_nonneg_right (h₂.trans h₄) hH))
      le_rfl) (by norm_num : (0:ℝ) ≤ 7^4)).trans ?_
  have h₅ : 7^4*3 ≤ A^4 := (show (7:ℝ)^4*3 ≤ 10^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) h₀ _)
  convert (mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ (A^36)⁻¹ * H)) using 1
  · ring
  field_simp
  ring

end Critical.Tangent.Even
