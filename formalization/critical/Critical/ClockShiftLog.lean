import Critical.ClockShiftExp

/-! A one-dimensional integral representation of the translated logarithmic heat leg. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open MeasureTheory Set

def integrand (x q : ℝ) :=
  ∫ s in (0:ℝ)..1/2, (q-1)*x*Real.exp (-(q*s)*x)

theorem integrand_cont (x : ℝ) : Continuous (integrand x) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun q s => (q-1)*x*Real.exp (-(q*s)*x))
  unfold Function.uncurry
  fun_prop

theorem halfJ_eq (x : ℝ) : halfJ x = ∫ q in (0:ℝ)..1, integrand x q := by
  let f (s q : ℝ) := (q-1)*x*Real.exp (-(q*s)*x)
  have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  have he : halfJ x = ∫ s in (0:ℝ)..1/2, ∫ q in (0:ℝ)..1, f s q := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs => ?_)
    rw [uIoc_of_le hh] at hs
    rw [show (cutoff (s*x)-1)/s = -((1-cutoff (s*x))/s) by ring,kernel_difference _ s hs.1,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro q _
    unfold f
    ring
  have hi : Integrable f.uncurry
      ((volume.restrict (Ioc (0:ℝ) (1/2))).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [he]
  unfold integrand
  simp_rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hh]
  exact integral_integral_swap hi

theorem integrand_eq (x : ℝ) {q : ℝ} (hq : 0 < q) :
    integrand x q = (1-q)/q*(Real.exp (-(q*x/2))-1) := by
  have hc : Continuous (fun s => (q-1)*x*Real.exp (-(q*s)*x)) := by fun_prop
  rw [integrand,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (1-q)/q*Real.exp (-(q*s)*x)) ?_ (hc.intervalIntegrable _ _)]
  · rw [mul_zero,neg_zero,zero_mul,Real.exp_zero,show -(q*(1/2))*x = -(q*x/2) by ring]
    ring
  intro s _
  convert (((((hasDerivAt_id' s).const_mul q).neg.mul_const x).exp).const_mul ((1-q)/q))
    using 1
  field_simp
  ring

def linearEntry (x h q : ℝ) :=
  ((q-1)/2*h + (1-q)*q/8*h^2)*Real.exp (-(q*x/2))

theorem integrand_error {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : q ∈ Ioc (0:ℝ) 1) :
    |integrand y q-integrand x q-linearEntry x (y-x) q| ≤ |y-x|^3 := by
  have hp := hq.1
  let R := Real.exp (-(q*y/2))-Real.exp (-(q*x/2))+(q*y/2-q*x/2)*Real.exp (-(q*x/2))-
    (q*y/2-q*x/2)^2/2*Real.exp (-(q*x/2))
  have he : |R| ≤ |q*y/2-q*x/2|^3 :=
    second_error (by positivity) (by positivity)
  have hf : integrand y q-integrand x q-linearEntry x (y-x) q = (1-q)/q*R := by
    rw [integrand_eq _ hp,integrand_eq _ hp]
    unfold linearEntry R
    field_simp
    ring
  have h₀ : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  rw [hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1-q)/q)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [show q*y/2-q*x/2 = q/2*(y-x) by ring,abs_mul,abs_of_pos (by positivity : 0 < q/2),
    mul_pow,← mul_assoc,show (1-q)/q*(q/2)^3 = (1-q)*q^2/8 by field_simp; ring]
  exact mul_le_of_le_one_left (by positivity) ((div_le_self (by positivity)
      (by norm_num : (1:ℝ) ≤ 8)).trans
    (mul_le_one₀ (sub_le_self _ hp.le) (sq_nonneg _) (pow_le_one₀ hp.le hq.2)))

end Critical.TwoLoop.Quadrature

