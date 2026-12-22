import Critical.AnnulusFreeRecovery
import Critical.AnnulusFreeAbsolute

/-! The two scalar normalizations only need inverse-polynomial accuracy. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
set_option maxHeartbeats 630000

variable {N θ H : ℝ} {n : ℕ} [NeZero n]

theorem View.envelope_limit (v : View n N θ) {C : ℝ} (hn : 64 ≤ N)
    (ht : θ ≤ 1/100000000) (hp : Price N θ C) (hu : (n:ℝ)*v.w ≤ 2*Real.exp 1*N^θ) :
    v.envelope ≤ N := by
  have hh : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hw := v.positive
  have hN := hp.positive
  have hk : 1 ≤ N := by linarith
  have hc : (n:ℝ)*v.w ≤ 8*N^θ := by
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h₀ : Real.exp ((1:ℝ)/2) ≤ 2 := by
      rw [show (1:ℝ)/2 = -(-(1/2)) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [Real.add_one_le_exp (-(1:ℝ)/2)]
    have he := pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2
    rw [sq,←Real.exp_add,add_halves] at he
    linarith only [he]
  have hs : 8 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hN.le]
    linarith
  have he : allowance N θ*(N^θ)^2 ≤ Real.sqrt N := by
    rw [allowance,← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk (by push_cast;linarith only [ht])
  rw [View.envelope,show Weight.profile_bound.choose^2 / ((1/(n:ℝ))^2/v.w^2) =
    Weight.profile_bound.choose^2 * ((n:ℝ)*v.w)^2 by field_simp; ring_nf; exact Or.inl trivial]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2)
    (sq_nonneg _)).trans ?_
  calc
    _ = (64*Weight.profile_bound.choose^2)*(N^θ)^2 := by ring
    _ ≤ (8*allowance N θ)*(N^θ)^2 := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hp.projection,sq_nonneg Weight.profile_bound.choose]) (sq_nonneg _)
    _ ≤ Real.sqrt N * Real.sqrt N := by
      rw [mul_assoc]
      exact mul_le_mul hs he (mul_nonneg (Real.rpow_nonneg hN.le _) (sq_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hN.le

theorem scaled_fee (hn : 64 ≤ N) (hh : 0 ≤ H) {e : ℝ} (he : 0 ≤ e)
    (hu : e ≤ N) :
    153*H/N^5 ≤ (N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*e) := by
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  have h₀ : N⁻¹ ≤ N^(-1/8:ℝ) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have h₁ := h₀.trans (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow hn' (show (0:ℝ) ≤ 1/5000 by norm_num)))
  have h₂ : (14688:ℝ) ≤ N^3 := by
    exact le_trans (by norm_num : (14688:ℝ) ≤ 64^3) (pow_le_pow_left₀ (by norm_num) hn _)
  have h₃ : 2+4*e ≤ 6*N := by linarith
  calc
    _ ≤ 153*H/N^5 * (2+4*e) / (2+4*e) := by rw [mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ 153*H/N^5 * (6*N) / (2+4*e) := by gcongr
    _ ≤ N⁻¹*H/8/2 / (2+4*e) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        _ = 14688 * H / (N^4 * 16) := by field_simp; ring
        _ ≤ N^3 * H / (N^4 * 16) := by gcongr
        _ = _ := by field_simp; ring
    _ ≤ _ := by gcongr

end Critical.Tangent.FreeSum
