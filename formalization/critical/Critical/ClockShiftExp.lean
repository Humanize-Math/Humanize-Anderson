import Critical.ClockAxisSlope

/-! Uniform Taylor errors on the nonnegative half-line. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open MeasureTheory Set

variable {x y : ℝ}

theorem first_lower (x y : ℝ) :
    0 ≤ Real.exp (-x) - Real.exp (-y) + (x-y)*Real.exp (-y) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos (-y)).le
  rw [← Real.exp_add,show y-x + -y = -x by ring] at he
  linarith only [he]

theorem first_error (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y) + (x-y)*Real.exp (-y)| ≤ (x-y)^2 := by
  rw [abs_of_nonneg (first_lower x y)]
  have he : |Real.exp (-y)-Real.exp (-x)| ≤ |x-y| := by
    have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    have hv := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    rw [abs_le]
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor
      · linarith only [first_lower y x,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h)]
      · linarith only [Real.exp_le_exp.mpr (neg_le_neg h),h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor
      · linarith only [Real.exp_le_exp.mpr (neg_le_neg h),h]
      · linarith only [first_lower x y,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]
  have h₀ : (x-y)*(Real.exp (-y)-Real.exp (-x)) ≤ (x-y)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,← sq_abs (x-y),sq]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  linarith only [first_lower y x,h₀]

theorem second_error (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y) + (x-y)*Real.exp (-y)
      - (x-y)^2/2*Real.exp (-y)| ≤ |x-y|^3 := by
  let f (z : ℝ) := Real.exp (-z) - Real.exp (-y) + (z-y)*Real.exp (-y)
    - (z-y)^2/2*Real.exp (-y)
  have hd (z : ℝ) : HasDerivAt f
      (-(Real.exp (-z)-Real.exp (-y)+(z-y)*Real.exp (-y))) z := by
    have h := hasDerivAt_id' z
    have h₀ := h.sub_const y
    convert (((h.neg.exp.sub_const (Real.exp (-y))).add (h₀.mul_const (Real.exp (-y)))).sub
      (((h₀.pow 2).div_const 2).mul_const (Real.exp (-y)))) using 1
    ring
  have hb (z : ℝ) (hz : z ∈ Icc (min x y) (max x y)) : ‖deriv f z‖ ≤ (x-y)^2 := by
    have hp := (le_min hx hy).trans hz.1
    have hh : |z-y| ≤ |x-y| := by
      rw [abs_le]
      rcases le_total x y with h|h
      · rw [min_eq_left h,max_eq_right h] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        constructor <;> linarith only [hz.1,hz.2]
      · rw [min_eq_right h,max_eq_left h] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        constructor <;> linarith only [hz.1,hz.2]
    rw [(hd z).deriv,norm_neg,Real.norm_eq_abs]
    refine (first_error hp hy).trans ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hh := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt) hb ⟨min_le_right x y,le_max_right x y⟩
    ⟨min_le_left x y,le_max_left x y⟩
  rw [show f y = 0 by simp [f],sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh.trans_eq (by rw [show |x-y|^3 = |x-y|^2 * |x-y| from pow_succ _ _,sq_abs])

theorem cutoff_error (hx : 0 ≤ x) :
    |2*(1-cutoff x)-x| ≤ 2*x^2 ∧ |1-cutoff x| ≤ x := by
  let f (q : ℝ) := Real.exp (-q*x)
  have hf : Continuous f := by unfold f; fun_prop
  have he (q : ℝ) (hq : q ∈ uIoc (0:ℝ) 1) : ‖f q - (1-q*x)‖ ≤ x^2 := by
    rw [uIoc_of_le zero_le_one] at hq
    have hp := mul_nonneg hq.1.le hx
    have hh := first_error hp le_rfl
    rw [neg_zero,Real.exp_zero,sub_zero,mul_one] at hh
    rw [Real.norm_eq_abs,show f q - (1-q*x) = Real.exp (-(q*x))-1+q*x by
      unfold f; rw [neg_mul]; ring]
    exact hh.trans (pow_le_pow_left₀ hp (mul_le_of_le_one_left hx hq.2) 2)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun q => 1-q*x)).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun q => q*x)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,integral_id] at hh
  change |2*(1-(∫ q in (0:ℝ)..1, f q))-x| ≤ _ ∧ |1-(∫ q in (0:ℝ)..1, f q)| ≤ _
  norm_num at hh
  refine ⟨by rw [abs_le]; constructor <;> linarith only [abs_le.mp hh],?_⟩
  have h₁ (q : ℝ) (hq : q ∈ uIoc (0:ℝ) 1) : ‖1-f q‖ ≤ x := by
    rw [uIoc_of_le zero_le_one] at hq
    unfold f
    rw [Real.norm_eq_abs,neg_mul]
    have hu := Physical.one_less_exp (mul_nonneg hq.1.le hx)
    rw [abs_of_nonneg hu.1]
    exact hu.2.1.trans (mul_le_of_le_one_left hx hq.2)
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const h₁
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub intervalIntegrable_const
    (hf.intervalIntegrable _ _),intervalIntegral.integral_const] at h₂
  simpa using h₂

end Critical.TwoLoop.Quadrature

