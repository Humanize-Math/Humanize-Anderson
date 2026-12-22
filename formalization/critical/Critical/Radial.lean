import Critical.HeatIntegrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The scalar radial averages in the first correction to the third cumulant

The parameter a below is the total exponential rate in the bracket, so
the two rates needed in the manuscript are a = 1 and a = 2.
-/

noncomputable section
namespace Critical.TwoLoop
open Set Real MeasureTheory Function

private abbrev U : Measure ℝ := volume.restrict (Ioc 0 1)
private abbrev L : Measure ℝ := volume.restrict (Ioi 0)

def radialK (x : ℝ) : ℝ := ∫ u in Ioc (0:ℝ) 1, exp (-u*x)

def radialJ (x : ℝ) : ℝ := ∫ t in Ioc (0:ℝ) 1, (radialK (t*x)-1)/t

theorem radialK_eq {x : ℝ} (hx : x ≠ 0) : radialK x = (1-exp (-x))/x := by
  have he (u : ℝ) : -u*x = -x*u := by ring
  unfold radialK
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hx), integral_exp]
  simp only [mul_zero, exp_zero, mul_one, smul_eq_mul]
  ring

private theorem k_meas : Measurable radialK := by
  let f (x u : ℝ) := exp (-u*x)
  have hm : Measurable (uncurry f) := by unfold f uncurry; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right (ν := U)).measurable

private theorem u_const (x : ℝ) : (∫ _ : ℝ, x ∂U) = x := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp

private theorem k_le {x : ℝ} (hx : 0 ≤ x) : radialK x ≤ 1 := by
  have hi : Integrable (fun u : ℝ => exp (-u*x)) U :=
    ((show Continuous (fun u : ℝ => exp (-u*x)) by fun_prop).intervalIntegrable 0 1).1
  refine (integral_mono_ae hi (integrable_const (1:ℝ)) ?_).trans_eq (u_const 1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1.le) hx)

/-- Obtain a Bochner Fubini exchange from the computed integral of each
nonnegative slice. This also supplies integrability in the reversed order. -/
private theorem swap_nonneg {ν : Measure ℝ} [SFinite ν]
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hf : Measurable (uncurry f))
    (hs : ∀ t ∈ Ioc (0:ℝ) 1, Integrable (f t) ν ∧
      (∀ᵐ x ∂ν, 0 ≤ f t x) ∧ (∫ x, f t x ∂ν) = g t)
    (hg : Integrable g U) :
    Integrable (fun x => ∫ t, f t x ∂U) ν ∧
    (∫ x, ∫ t, f t x ∂U ∂ν) = ∫ t, g t ∂U := by
  have hi : Integrable (uncurry f) (U.prod ν) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_, hg.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hs t ht).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← (hs t ht).2.2]
      exact integral_congr_ae ((hs t ht).2.1.mono fun _ hx => (Real.norm_of_nonneg hx).symm)
  refine ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (hs t ht).2.2

private theorem u_recip {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Integrable (fun u => 1/(a+b*u)) U := by
  suffices ContinuousOn (fun u => 1/(a+b*u)) (Icc 0 1) from
    (this.intervalIntegrable_of_Icc zero_le_one).1
  refine continuousOn_const.div (by fun_prop) ?_
  intro x hx
  have := hx.1
  positivity

private theorem int_recip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u, 1/(a+b*u) ∂U) = (log (a+b)-log a)/b := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_mul (fun y : ℝ => 1/y) hb.ne' a]
  simp only [mul_zero, mul_one, add_zero, smul_eq_mul]
  rw [integral_one_div_of_pos ha (by positivity), log_div (by positivity) ha.ne']
  ring

private theorem k_average {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Integrable (fun x => exp (-a*x)*radialK (b*x)) L ∧
    (∫ x, exp (-a*x)*radialK (b*x) ∂L) = ∫ u, 1/(a+b*u) ∂U := by
  let f (u x : ℝ) := exp (-(a+b*u)*x)
  have h (x : ℝ) : exp (-a*x)*radialK (b*x) = ∫ u, f u x ∂U := by
    rw [radialK, ← integral_const_mul]
    congr 1
    funext u
    rw [← exp_add]
    unfold f
    ring_nf
  simp_rw [h]
  refine swap_nonneg (f := f) (by unfold uncurry f; fun_prop) ?_ (u_recip ha hb)
  intro u hu
  have := hu.1
  have hp : -(a+b*u) < 0 := neg_neg_of_pos (by positivity)
  refine ⟨integrableOn_exp_mul_Ioi hp 0, .of_forall fun x => (exp_pos _).le, ?_⟩
  unfold f L
  rw [integral_exp_mul_Ioi hp, mul_zero, exp_zero, neg_div_neg_eq]

theorem radialK_bracket {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), exp (-a*x)*radialK x) = log (1+1/a) := by
  have h := (k_average ha zero_le_one).2.trans (int_recip ha zero_lt_one)
  simp only [one_mul, div_one] at h
  rw [h, ← log_div (by positivity) ha.ne', add_div, div_self ha.ne']

/-- The nonnegative integrand that remains after the Laplace transform
and division by the source time t. -/
private def jCoeff (a t : ℝ) : ℝ := ∫ u, (u/a)*(1/(2*a+u*t)) ∂U

private theorem log_slice {a : ℝ} (ha : 0 < a) :
    Integrable (fun u => log (a+u)) U ∧
    (∫ u, log (a+u) ∂U) = (a+1)*log (a+1)-a*log a-1 := by
  constructor
  · suffices ContinuousOn (fun u => log (a+u)) (Icc 0 1) from
      (this.intervalIntegrable_of_Icc zero_le_one).1
    refine ContinuousOn.log (by fun_prop) ?_
    intro x hx
    have := hx.1
    positivity
  · rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_left log a, integral_log, add_zero]
    ring

private theorem jCoeff_average {a : ℝ} (ha : 0 < a) :
    Integrable (jCoeff a) U ∧
    (∫ t, jCoeff a t ∂U) = (2+1/a)*log (1+1/(2*a)) - 1/a := by
  let f (u t : ℝ) := (u/a)*(1/(2*a+u*t))
  let g (u : ℝ) := (log (2*a+u)-log (2*a))/a
  have ha' : 0 < 2*a := by positivity
  obtain ⟨hl, hv⟩ := log_slice ha'
  have hg : Integrable g U := (hl.sub (integrable_const _)).div_const a
  have hs (u : ℝ) (hu : u ∈ Ioc 0 1) : Integrable (f u) U ∧
      (∀ᵐ t ∂U, 0 ≤ f u t) ∧ (∫ t, f u t ∂U) = g u := by
    have hp := hu.1
    refine ⟨(u_recip ha' hp.le).const_mul _, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have := ht.1
      unfold f
      positivity
    · unfold f g
      rw [integral_const_mul, int_recip ha' hp]
      field_simp
      ring
  obtain ⟨hi, he⟩ := swap_nonneg (f := f) (by unfold uncurry f; fun_prop) hs hg
  refine ⟨hi, he.trans ?_⟩
  unfold g
  rw [integral_div, integral_sub hl (integrable_const _), hv, u_const,
    show 1+1/(2*a) = (2*a+1)/(2*a) by rw [add_div, div_self ha'.ne'],
    log_div (by positivity) ha'.ne']
  field_simp
  ring

private def jSlice (a t x : ℝ) : ℝ :=
  (exp (-a*x)-exp (-a*x)*radialK (t/2*x))/t

private theorem j_integral {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Integrable (jSlice a t) L ∧ (∀ᵐ x ∂L, 0 ≤ jSlice a t x) ∧
    (∫ x, jSlice a t x ∂L) = jCoeff a t := by
  have hb : 0 ≤ t/2 := by positivity
  obtain ⟨hi, he⟩ := k_average ha hb
  have hp := neg_neg_of_pos ha
  have hx : Integrable (fun x => exp (-a*x)) L := integrableOn_exp_mul_Ioi hp 0
  refine ⟨(hx.sub hi).div_const _, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
    exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right
      (exp_pos _).le (k_le (mul_nonneg hb (le_of_lt h))))) ht.le
  · unfold jSlice
    rw [integral_div, integral_sub hx hi, he]
    have hval : (∫ x, exp (-a*x) ∂L) = 1/a := by
      unfold L
      rw [integral_exp_mul_Ioi hp, mul_zero, exp_zero, neg_div_neg_eq]
    rw [hval, ← u_const (1/a), ← integral_sub (integrable_const _) (u_recip ha hb),
      ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have := hu.1
    field_simp
    ring

theorem radialJ_bracket {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), exp (-a*x)*radialJ (x/2)) =
      1/a - (2+1/a)*log (1+1/(2*a)) := by
  obtain ⟨hg, hval⟩ := jCoeff_average ha
  have hm : Measurable (uncurry (jSlice a)) := by
    unfold uncurry jSlice
    have hk : Measurable (fun p : ℝ × ℝ => radialK (p.1/2*p.2)) :=
      k_meas.comp (by fun_prop)
    exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-a*p.2))).sub
      ((by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-a*p.2))).mul hk)).div measurable_fst
  have hf := (swap_nonneg hm (fun _ ht => j_integral ha ht.1) hg).2
  have eq (x : ℝ) : exp (-a*x)*radialJ (x/2) = -(∫ t, jSlice a t x ∂U) := by
    rw [radialJ, ← integral_const_mul, ← integral_neg]
    congr 1
    funext t
    unfold jSlice
    rw [show t*(x/2) = t/2*x by ring]
    ring
  simp_rw [eq]
  rw [integral_neg, hf, hval]
  ring

theorem radial_exp {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), exp (-a*x)) = 1/a := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha), mul_zero, exp_zero, neg_div_neg_eq]

theorem radial_first {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), exp (-a*x)*x) = 1/a^2 := by
  have he : (∫ x in Ioi (0:ℝ), exp (-x)*x) = 1 := by
    have hg := Real.Gamma_eq_integral (show (0:ℝ) < 1+1 by norm_num)
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul, add_sub_cancel_right] at hg
    simpa only [Real.rpow_one] using hg.symm
  have hh := integral_comp_mul_left_Ioi (fun y => exp (-y)*y) 0 ha
  rw [mul_zero, he, smul_eq_mul] at hh
  have hh' (x : ℝ) : exp (-(a*x))*(a*x) = (exp (-a*x)*x)*a := by rw [neg_mul]; ring
  simp_rw [hh'] at hh
  rw [integral_mul_const] at hh
  apply (mul_left_inj' ha.ne').mp
  rw [hh]
  field_simp
  ring

private theorem k_first {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x => exp (-a*x)*x*radialK (b*x)) L ∧
    (∫ x, exp (-a*x)*x*radialK (b*x) ∂L) = (1/a-1/(a+b))/b := by
  have hab := add_pos ha hb
  have he : (fun x => exp (-a*x)*x*radialK (b*x)) =ᵐ[L]
      (fun x => (exp (-a*x)-exp (-(a+b)*x))/b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp : 0 < x := hx
    rw [radialK_eq (by positivity), show -(a+b)*x = -a*x + -(b*x) by ring, exp_add]
    field_simp
    ring
  have hi : Integrable (fun x => exp (-a*x)) L :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hj : Integrable (fun x => exp (-(a+b)*x)) L :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hab) 0
  refine ⟨((hi.sub hj).div_const b).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_div, integral_sub hi hj, radial_exp ha, radial_exp hab]

theorem angular_k {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), exp (-x)*x*radialK (b*x)) = 1/(1+b) := by
  have h := (k_first zero_lt_one hb).2
  simp only [neg_mul, one_mul, one_div] at h
  rw [h]
  field_simp
  ring

/-- Average J over the squared length of a standard four-dimensional
momentum with density π⁻² exp(−|p|²). -/
theorem angular_j :
    (∫ x in Ioi (0:ℝ), exp (-x)*x*radialJ (x/2)) = -log (3/2) := by
  let f (t x : ℝ) := (exp (-x)*x - exp (-x)*x*radialK (t/2*x))/t
  have hx : (∫ x, exp (-x)*x ∂L) = 1 := by
    simpa only [neg_mul, one_mul, one_pow, div_one] using radial_first zero_lt_one
  have hi : Integrable (fun x => exp (-x)*x) L := by
    by_contra hn
    rw [integral_undef hn] at hx
    exact zero_ne_one hx
  have hm : Measurable (uncurry f) := by
    unfold uncurry f
    have hk : Measurable (fun p : ℝ × ℝ => radialK (p.1/2*p.2)) :=
      k_meas.comp (by fun_prop)
    have h : Measurable (fun p : ℝ × ℝ => exp (-p.2)*p.2) := by fun_prop
    exact (h.sub (h.mul hk)).div measurable_fst
  have hs (t : ℝ) (ht : t ∈ Ioc 0 1) : Integrable (f t) L ∧
      (∀ᵐ x ∂L, 0 ≤ f t x) ∧ (∫ x, f t x ∂L) = 1/(2+1*t) := by
    have hp := ht.1
    have hb := half_pos hp
    have hj := (k_first zero_lt_one hb).1
    simp only [neg_mul, one_mul] at hj
    refine ⟨(hi.sub hj).div_const _, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
      have hpos : 0 < x := h
      exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right
        (by positivity) (k_le (mul_nonneg hb.le hpos.le)))) hp.le
    · unfold f
      rw [integral_div, integral_sub hi hj, hx, angular_k hb]
      field_simp
      ring
  have h2 : (0:ℝ)<2 := by norm_num
  have hf := (swap_nonneg hm hs (u_recip h2 zero_le_one)).2
  have eq (x : ℝ) : exp (-x)*x*radialJ (x/2) = -(∫ t, f t x ∂U) := by
    rw [radialJ, ← integral_const_mul, ← integral_neg]
    congr 1
    funext t
    unfold f
    rw [show t*(x/2) = t/2*x by ring]
    ring
  simp_rw [eq]
  rw [integral_neg, hf, int_recip h2 zero_lt_one, log_div (by norm_num) h2.ne']
  norm_num

/-- The order |a|² contribution of the J term after differentiating
its heat representation and setting t = u/2. -/
def jSlope : ℝ := -(1/4)*(∫ u in (0:ℝ)..1, 1/(1+(1/2)*u)^2)

theorem jSlope_eq : jSlope = -(1/6) := by
  rw [jSlope, affine_inverse_square zero_lt_one (by norm_num)]
  norm_num

def avgK (a : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), exp (-a*x)*radialK x
def avgJ (a : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), exp (-a*x)*radialJ (x/2)
def avgE (a : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), exp (-a*x)
def avgX (a : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), exp (-a*x)*x
def avgXK (a : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), exp (-a*x)*x*radialK (1*x)

def integratedBinary (i z : ℝ) : ℝ :=
  2*binaryPiece i z 3 (avgE 1) (avgK 1) (avgJ 1) (avgE 2) +
  6*binaryPiece i z 3 (avgE 2) (avgK 2) (avgJ 2) (avgE 3) +
  2*binaryPiece i z 2 (avgE 2) (avgK 2) (avgJ 2) (avgE 3)

theorem integratedBinary_eq (i z : ℝ) : integratedBinary i z = binary i z := by
  have h2 : (0:ℝ)<2 := by norm_num
  unfold integratedBinary avgE avgK avgJ binary
  rw [radial_exp zero_lt_one, radial_exp h2, radial_exp (by norm_num : (0:ℝ)<3),
    radialK_bracket zero_lt_one, radialK_bracket h2,
    radialJ_bracket zero_lt_one, radialJ_bracket h2]
  norm_num

def integratedMean (i z : ℝ) : ℝ :=
  -(i*(12*(4*avgK 1 + 2*avgE 1) + 2*(4*avgK 2 + 2*avgE 2)) +
    2*z*(4*avgXK 2 + 2*avgX 2))

theorem integratedMean_eq (i z : ℝ) : integratedMean i z = meanTerm i z := by
  have h2 : (0:ℝ)<2 := by norm_num
  unfold integratedMean avgK avgE avgXK avgX meanTerm
  rw [radialK_bracket zero_lt_one, radialK_bracket h2, radial_exp zero_lt_one, radial_exp h2,
    (k_first h2 zero_lt_one).2, radial_first h2]
  norm_num

def integratedAlpha (i z : ℝ) : ℝ :=
  -(1/2)*(2*i*(i*(2*(1-avgXK 1)+3*(∫ x in Ioi (0:ℝ), exp (-x)*x*radialJ (x/2))) -
    2*(1-avgX 2)*z) + 2*(-i)^2 - (8*i)*(-i))

theorem integratedAlpha_eq (i z : ℝ) : integratedAlpha i z = alphaOne i z := by
  unfold integratedAlpha avgXK avgX alphaOne
  rw [angular_j, (k_first zero_lt_one zero_lt_one).2, radial_first (by norm_num : (0:ℝ)<2)]
  ring

def integratedVariance (i z : ℝ) : ℝ :=
  4*i*(integratedBinary i z + integratedMean i z +
    i*heatValue (combine (table configA) (table configB))) + 8*integratedAlpha i z

theorem integratedVariance_eq (i z : ℝ) : integratedVariance i z = heatVariance i z := by
  unfold integratedVariance heatVariance
  rw [integratedBinary_eq, integratedMean_eq, integratedAlpha_eq]

def integratedKinetic (i z : ℝ) : ℝ :=
  -2*i*(i*(1+3*jSlope)-2*z) + 2*i^2 + 4*(-i)*z - (8*i)*z

theorem integratedKinetic_eq (i z : ℝ) : integratedKinetic i z = kinetic i z := by
  unfold integratedKinetic kinetic
  rw [jSlope_eq]
  ring

/-- All scalar integrals of the correction, including the joined fourth
cumulant, evaluated before the clock change of variables. -/
theorem integrated_clock_coefficient {i : ℝ} (hi : i ≠ 0) (z : ℝ) :
    (integratedVariance i z - 2*integratedKinetic i z)/(8*i)^2 = 21/32 := by
  rw [integratedVariance_eq, integratedKinetic_eq]
  exact heat_clock_coefficient hi z

end Critical.TwoLoop
