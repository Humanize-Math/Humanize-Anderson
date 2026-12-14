import PAM4D.HeatFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PAM4D

/-- Heat-path integrand defining the propagator at the scale `s`. -/
def heatPathIntegrand4 (L : ℝ) [Fact (0 < L)] (m : ℂ) (t : ℝ) (x : PAMTorus L) : ℂ :=
  Complex.exp (-m * (t : ℂ)) * (compactTorusHeat4 L t x : ℂ)

def heatPath4 (L : ℝ) [Fact (0 < L)] (m : ℂ) (s : ℝ) (x : PAMTorus L) : ℂ :=
  ∫ t in Ioc (0 : ℝ) s, heatPathIntegrand4 L m t x

def resolventHeat4 (L : ℝ) [Fact (0 < L)] (m : ℂ) (x : PAMTorus L) : ℂ :=
  ∫ t in Ioi (0 : ℝ), heatPathIntegrand4 L m t x

private theorem heatPathIntegrand4_measurable (L : ℝ) [Fact (0 < L)] (m : ℂ) :
    Measurable (Function.uncurry (heatPathIntegrand4 L m)) := by
  refine Measurable.mul ?_ (Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_joint_measurable L))
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).cexp

private theorem heatPathIntegrand4_enorm (L : ℝ) [Fact (0 < L)] (m : ℂ) (t : ℝ) (x : PAMTorus L) :
    ‖heatPathIntegrand4 L m t x‖ₑ = ENNReal.ofReal (Real.exp (-m.re * t)) *
      ENNReal.ofReal (compactTorusHeat4 L t x) := by
  have hnn : 0 ≤ compactTorusHeat4 L t x := periodHeat4Real_nonneg _ _ _
  rw [← ofReal_norm_eq_enorm, heatPathIntegrand4, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real,
    Real.norm_of_nonneg hnn, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem compactTorusHeat4_lintegral (L : ℝ) [hL : Fact (0 < L)] {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (compactTorusHeat4 L t x)) = 1 := by
  rw [← (torusProjection4_measurePreserving L).lintegral_comp
    ((compactTorusHeat4_measurable L t).ennreal_ofReal)]
  simp_rw [compactTorusHeat4_projection, periodHeat4Real,
    ENNReal.ofReal_toReal (periodHeat4_finite hL.out ht _).ne]
  exact periodHeat4_mass hL.out ht

private theorem heatPathIntegrand4_integrable_restrict (L : ℝ) [Fact (0 < L)] (m : ℂ) {U : Set ℝ}
    (hU : MeasurableSet U) (hpos : U ⊆ Ioi 0)
    (hAmp : IntegrableOn (fun s : ℝ => Real.exp (-m.re * s)) U) :
    Integrable (Function.uncurry (heatPathIntegrand4 L m)) ((volume.restrict U).prod volume) := by
  have hm := heatPathIntegrand4_measurable L m
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  have hd : (∫⁻ t in U, ∫⁻ x : PAMTorus L, ‖heatPathIntegrand4 L m t x‖ₑ) =
      ∫⁻ t in U, ENNReal.ofReal (Real.exp (-m.re * t)) := by
    apply setLIntegral_congr_fun hU
    filter_upwards with t ht
    simp_rw [heatPathIntegrand4_enorm]
    rw [lintegral_const_mul _ (compactTorusHeat4_measurable L t).ennreal_ofReal, compactTorusHeat4_lintegral L (hpos ht), mul_one]
  change (∫⁻ t in U, ∫⁻ x : PAMTorus L, ‖heatPathIntegrand4 L m t x‖ₑ) < ∞
  rw [hd]
  have hfin := hasFiniteIntegral_iff_enorm.mp hAmp.hasFiniteIntegral
  simpa only [Real.enorm_of_nonneg (Real.exp_nonneg _)] using hfin

private theorem heatPathIntegrand4_integrable_Ioc (L : ℝ) [Fact (0 < L)] (m : ℂ) (s : ℝ) :
    Integrable (Function.uncurry (heatPathIntegrand4 L m))
      ((volume.restrict (Ioc (0 : ℝ) s)).prod volume) := by
  refine heatPathIntegrand4_integrable_restrict L m measurableSet_Ioc (fun _ hx => hx.1) ?_
  have hc : Continuous (fun t : ℝ => Real.exp (-m.re * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem heatPathIntegrand4_integrable_Ioi (L : ℝ) [Fact (0 < L)] (m : ℂ) (hm : 0 < m.re) :
    Integrable (Function.uncurry (heatPathIntegrand4 L m)) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  exact heatPathIntegrand4_integrable_restrict L m measurableSet_Ioi (fun _ hx => hx)
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) 0)

/-- The finite-time kernel is Haar-integrable on the actual compact torus,
so it can be used as the connector in the finite operator construction. -/
theorem heatPath4_integrable (L : ℝ) [Fact (0 < L)] (m : ℂ) (s : ℝ) :
    Integrable (heatPath4 L m s) := by
  let F := Function.uncurry (heatPathIntegrand4 L m)
  have h := (heatPathIntegrand4_integrable_Ioc L m s).swap.integral_prod_left
  exact h

/-- The integrated heat propagator rescales with exponent two in four
    dimensions. Coordinates on the two tori are related by their lifts. -/
theorem heatPath4_dilation {L ε s : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]
    (hε : 0 < ε) (hs : 0 ≤ s) (m : ℂ) (z : Coordinates 4) :
    heatPath4 L m (ε ^ 2 * s) (torusProjection4 L (ε • z)) =
      (ε : ℂ)⁻¹ ^ 2 * heatPath4 (L / ε) ((ε : ℂ) ^ 2 * m) s (torusProjection4 (L / ε) z) := by
  have hchange (a : ℝ) :
      heatPathIntegrand4 L m (ε ^ 2 * a) (torusProjection4 L (ε • z)) =
        (ε : ℂ)⁻¹ ^ 4 *
          heatPathIntegrand4 (L / ε) ((ε : ℂ) ^ 2 * m) a (torusProjection4 (L / ε) z) := by
    simp only [heatPathIntegrand4, compactTorusHeat4_projection, periodHeat4Real_dilation hε,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have h : -m * ((ε : ℂ) ^ 2 * (a : ℂ)) = -((ε : ℂ) ^ 2 * m) * (a : ℂ) := by ring
    rw [h]
    ring
  have hscale : 0 < ε ^ 2 := sq_pos_of_pos hε
  simp only [heatPath4, ← intervalIntegral.integral_of_le (mul_nonneg hscale.le hs),
    ← intervalIntegral.integral_of_le hs]
  rw [← show ε ^ 2 * (0 : ℝ) = 0 by ring, ← intervalIntegral.smul_integral_comp_mul_left]
  simp_rw [hchange]
  rw [intervalIntegral.integral_const_mul, Complex.real_smul, Complex.ofReal_pow]
  have hn : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  field_simp [hn]
  ring

theorem resolventHeat4_integrable (L : ℝ) [Fact (0 < L)] (m : ℂ) (hm : 0 < m.re) :
    Integrable (resolventHeat4 L m) :=
  (heatPathIntegrand4_integrable_Ioi L m hm).swap.integral_prod_left

private theorem heatPathIntegrand4_integral (L : ℝ) [Fact (0 < L)] (m : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ x, heatPathIntegrand4 L m t x) = Complex.exp (-m * (t : ℂ)) := by
  simp_rw [heatPathIntegrand4, integral_const_mul, integral_complex_ofReal, compactTorusHeat4_mass L ht,
    Complex.ofReal_one, mul_one]

/-- The actual finite propagator’s zero mode is exactly the integrated
mass factor. This is the stationary vertex input used by the RG recursion. -/
theorem heatPath4_zeroMode (L : ℝ) [Fact (0 < L)] (m : ℂ) (s : ℝ) :
    (∫ x, heatPath4 L m s x) = ∫ t in Ioc (0 : ℝ) s, Complex.exp (-m * (t : ℂ)) := by
  unfold heatPath4
  rw [← integral_integral_swap (heatPathIntegrand4_integrable_Ioc L m s)]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun _ ht => heatPathIntegrand4_integral L m ht.1

/-- The terminal kernel has the exact reciprocal mass as its constant mode. -/
theorem resolventHeat4_zeroMode (L : ℝ) [Fact (0 < L)] (m : ℂ) (hm : 0 < m.re) :
    (∫ x, resolventHeat4 L m x) = m⁻¹ := by
  unfold resolventHeat4
  rw [← integral_integral_swap (heatPathIntegrand4_integrable_Ioi L m hm)]
  calc
    _ = ∫ t in Ioi (0 : ℝ), Complex.exp (-m * (t : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun _ ht => heatPathIntegrand4_integral L m ht
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi (show (-m).re < 0 by simpa using neg_neg_of_pos hm),
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- The terminal operator is the free massive resolvent on every Fourier
mode of the physical Haar torus. This uses the actual heat-path integral. -/
theorem resolventHeat4_fourierMultiplier (L : ℝ) [Fact (0 < L)] (m : ℂ) (hm : 0 < m.re) (k : Grid 4) :
    (∫ x, resolventHeat4 L m x * compactTorusCharacter L k x) =
      (m + ((squareSum (periodicFrequency L k) : ℝ) : ℂ))⁻¹ := by
  let a := squareSum (periodicFrequency L k)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun t x => heatPathIntegrand4 L m t x * compactTorusCharacter L k x
  have hI : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (heatPathIntegrand4_integrable_Ioi L m hm).norm.mono' ?_ ?_
    · exact ((heatPathIntegrand4_measurable L m).mul ((compactTorusCharacter_measurable L k).comp
        measurable_snd)).aestronglyMeasurable
    · filter_upwards with z
      change ‖heatPathIntegrand4 L m z.1 z.2 * compactTorusCharacter L k z.2‖ ≤ _
      rw [norm_mul, compactTorusCharacter_norm, mul_one]
      rfl
  have hF {t : ℝ} (ht : 0 < t) : (∫ x, F t x) = Complex.exp (-(m + (a : ℂ)) * (t : ℂ)) := by
    have hid (x : PAMTorus L) : F t x = Complex.exp (-m * (t : ℂ)) *
        ((compactTorusHeat4 L t x : ℂ) * compactTorusCharacter L k x) := by
      simp only [F, heatPathIntegrand4, mul_assoc]
    simp_rw [hid]
    rw [integral_const_mul, compactTorusHeat4_fourierMultiplier L ht k, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [a]
    ring
  calc
    _ = ∫ x, ∫ t, F t x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [resolventHeat4, F, integral_mul_const]
      rfl
    _ = ∫ t, (∫ x, F t x) ∂μ := (integral_integral_swap hI).symm
    _ = ∫ t in Ioi (0 : ℝ), Complex.exp (-(m + (a : ℂ)) * (t : ℂ)) := by
      exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => hF ht)
    _ = _ := by
      have hma : (-(m + (a : ℂ))).re < 0 := by
        rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
        exact neg_neg_of_pos (add_pos_of_pos_of_nonneg hm (squareSum_nonneg _))
      rw [integral_exp_mul_complex_Ioi hma, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        neg_div_neg_eq, one_div]

end PAM4D
