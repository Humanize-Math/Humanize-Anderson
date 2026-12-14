import PAM4D.ComplexHeat
import PAM4D.HeatResolvent

/-!
# The angled heat path on the compact four-dimensional torus

The angular parameter is supplied as a complex unit `u`. Positivity of
`u.re` controls the heat kernels, and positivity of `(m * u).re` controls
the infinite Laplace integration. Every Fourier test uses the same Haar
volume as the physical torus.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval

noncomputable section

namespace PAM4D

/-- Heat at time `u t`, extended by zero before the path starts. -/
def angledTorusHeat4 (L : ℝ) [Fact (0 < L)] (u : ℂ) (t : ℝ) (x : PAMTorus L) : ℂ :=
  if 0 < t then compactTorusComplexHeat4 L (u * (t : ℂ)) x else 0

def angledHeatPathIntegrand4 (L : ℝ) [Fact (0 < L)] (u m : ℂ) (t : ℝ) (x : PAMTorus L) : ℂ :=
  u * Complex.exp (-(m * u) * (t : ℂ)) * angledTorusHeat4 L u t x

def angledHeatPath4 (L : ℝ) [Fact (0 < L)] (u m : ℂ) (s : ℝ) (x : PAMTorus L) : ℂ :=
  ∫ t in Ioc (0 : ℝ) s, angledHeatPathIntegrand4 L u m t x

def angledResolventHeat4 (L : ℝ) [Fact (0 < L)] (u m : ℂ) (x : PAMTorus L) : ℂ :=
  ∫ t in Ioi (0 : ℝ), angledHeatPathIntegrand4 L u m t x

private theorem angled_time_re (u : ℂ) (t : ℝ) : (u * (t : ℂ)).re = u.re * t := by
  simp [Complex.mul_re]

private theorem angled_time_norm {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖u * (t : ℂ)‖ = t := by
  rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg ht, one_mul]

private theorem angled_unit_time_nonzero {u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : 0 < t) :
    u * (t : ℂ) ≠ 0 := by
  apply norm_pos_iff.mp
  rwa [angled_time_norm hu ht.le]

theorem angledTorusHeat4_joint_measurable (L : ℝ) [hL : Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) : Measurable (Function.uncurry (angledTorusHeat4 L u)) := by
  let term (k : Grid 4) (z : ℝ × PAMTorus L) :=
    complexHeat4 (u * (z.1 : ℂ)) (torusRepresentative4 L z.2 + gridPoint L k)
  have hm (k : Grid 4) : Measurable (term k) := by
    have hTime : Measurable (fun z : ℝ × PAMTorus L => u * (z.1 : ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)
    have hSpace : Measurable (fun z : ℝ × PAMTorus L => torusRepresentative4 L z.2 + gridPoint L k) :=
      ((torusRepresentative4_measurable L).comp measurable_snd).add_const _
    have hSq : Measurable (fun z : ℝ × PAMTorus L => squareSum (torusRepresentative4 L z.2 + gridPoint L k)) := by
      unfold squareSum
      exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hSpace).pow_const _
    unfold term complexHeat4
    exact ((measurable_const.mul hTime).inv.pow_const 2).mul
      ((Complex.continuous_ofReal.measurable.comp (hSq.div_const 4).neg).mul hTime.inv).cexp
  let approx (S : Finset (Grid 4)) (z : ℝ × PAMTorus L) :=
    if 0 < z.1 then (∑ k ∈ S, term k z) else 0
  have hpos : MeasurableSet {z : ℝ × PAMTorus L | 0 < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Grid 4))) (f := approx)
    (fun S => Measurable.ite hpos (Finset.measurable_sum _ (fun k _ => hm k)) measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro z
  by_cases ht : 0 < z.1
  · have hSector : u.re * ‖u * (z.1 : ℂ)‖ ≤ (u * (z.1 : ℂ)).re := by
      rw [angled_time_norm hu ht.le, angled_time_re]
    have hSum := (periodComplexHeat4_sector_bound hL.out huRe (angled_unit_time_nonzero hu ht)
      hSector (torusRepresentative4 L z.2)).1.of_norm.hasSum
    simpa only [approx, Function.uncurry, angledTorusHeat4, if_pos ht, term,
      compactTorusComplexHeat4, periodComplexHeat4] using hSum
  · simp only [approx, Function.uncurry, angledTorusHeat4, if_neg ht, tendsto_const_nhds]

theorem angledHeatPathIntegrand4_joint_measurable (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) :
    Measurable (Function.uncurry (angledHeatPathIntegrand4 L u m)) := by
  exact (measurable_const.mul ((measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp measurable_fst)).cexp)).mul
      (angledTorusHeat4_joint_measurable L hu huRe)

private theorem angled_heat_majorant (L : ℝ) [hL : Fact (0 < L)] {u : ℂ} {κ t : ℝ}
    (hu : ‖u‖ = 1) (hκ : 0 < κ) (hku : κ ≤ u.re) (ht : 0 < t) (x : PAMTorus L) :
    ‖angledTorusHeat4 L u t x‖ ≤ κ⁻¹ ^ 2 * compactTorusHeat4 L (t / κ) x := by
  have hSector : κ * ‖u * (t : ℂ)‖ ≤ (u * (t : ℂ)).re := by
    rw [angled_time_norm hu ht.le, angled_time_re]
    exact mul_le_mul_of_nonneg_right hku ht.le
  have h := (periodComplexHeat4_sector_bound hL.out hκ (angled_unit_time_nonzero hu ht)
    hSector (torusRepresentative4 L x)).2
  simpa only [angledTorusHeat4, if_pos ht, compactTorusComplexHeat4, compactTorusHeat4,
    angled_time_norm hu ht.le] using h

private theorem angled_integrand_majorant (L : ℝ) [Fact (0 < L)] {u : ℂ} {κ t : ℝ}
    (hu : ‖u‖ = 1) (hκ : 0 < κ) (hku : κ ≤ u.re) (ht : 0 < t) (m : ℂ) (x : PAMTorus L) :
    ‖angledHeatPathIntegrand4 L u m t x‖ₑ ≤
      ENNReal.ofReal (κ⁻¹ ^ 2 * Real.exp (-(m * u).re * t)) *
        ENNReal.ofReal (compactTorusHeat4 L (t / κ) x) := by
  have hR : (-(m * u) * (t : ℂ)).re = -(m * u).re * t := by
    rw [angled_time_re, Complex.neg_re]
  rw [← ofReal_norm_eq_enorm, angledHeatPathIntegrand4, norm_mul, norm_mul, hu, one_mul,
    Complex.norm_exp, hR, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-(m * u).re * t) * (κ⁻¹ ^ 2 * compactTorusHeat4 L (t / κ) x) :=
      mul_le_mul_of_nonneg_left (angled_heat_majorant L hu hκ hku ht x) (Real.exp_nonneg _)
    _ = _ := by ring

private theorem positive_torus_heat_mass (L : ℝ) [hL : Fact (0 < L)] {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (compactTorusHeat4 L t x)) = 1 := by
  rw [← (torusProjection4_measurePreserving L).lintegral_comp
    ((compactTorusHeat4_measurable L t).ennreal_ofReal)]
  simp_rw [compactTorusHeat4_projection, periodHeat4Real,
    ENNReal.ofReal_toReal (periodHeat4_finite hL.out ht _).ne]
  exact periodHeat4_mass hL.out ht

private theorem angledIntegrand_integrable_restrict (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {U : Set ℝ}
    (hU : MeasurableSet U) (hUpos : U ⊆ Ioi 0)
    (hDecay : IntegrableOn (fun t : ℝ => Real.exp (-(m * u).re * t)) U) :
    Integrable (Function.uncurry (angledHeatPathIntegrand4 L u m)) ((volume.restrict U).prod volume) := by
  have hm := angledHeatPathIntegrand4_joint_measurable L hu huRe m
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  have hDecay' : (∫⁻ t in U, ENNReal.ofReal (Real.exp (-(m * u).re * t))) < ∞ := by
    have h := hasFiniteIntegral_iff_enorm.mp hDecay.hasFiniteIntegral
    simpa only [Real.enorm_of_nonneg (Real.exp_nonneg _)] using h
  change (∫⁻ t in U, ∫⁻ x, ‖angledHeatPathIntegrand4 L u m t x‖ₑ) < ∞
  calc
    _ ≤ ∫⁻ t in U, ENNReal.ofReal (u.re⁻¹ ^ 2 * Real.exp (-(m * u).re * t)) := by
      apply setLIntegral_mono' hU
      intro t ht
      have hpos : 0 < t := hUpos ht
      refine (lintegral_mono fun x => angled_integrand_majorant L hu huRe le_rfl hpos m x).trans_eq ?_
      rw [lintegral_const_mul _ (compactTorusHeat4_measurable L (t / u.re)).ennreal_ofReal,
        positive_torus_heat_mass L (div_pos hpos huRe), mul_one]
    _ = ENNReal.ofReal (u.re⁻¹ ^ 2) * (∫⁻ t in U, ENNReal.ofReal (Real.exp (-(m * u).re * t))) := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg u.re⁻¹)]
      exact lintegral_const_mul _ ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable.ennreal_ofReal)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDecay'

theorem angledIntegrand_integrable_Ioc (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (s : ℝ) :
    Integrable (Function.uncurry (angledHeatPathIntegrand4 L u m))
      ((volume.restrict (Ioc (0 : ℝ) s)).prod volume) := by
  refine angledIntegrand_integrable_restrict L hu huRe m measurableSet_Ioc (fun _ hx => hx.1) ?_
  have hc : Continuous (fun t : ℝ => Real.exp (-(m * u).re * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem angledIntegrand_integrable_Ioi (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re) :
    Integrable (Function.uncurry (angledHeatPathIntegrand4 L u m))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
  angledIntegrand_integrable_restrict L hu huRe m measurableSet_Ioi (fun _ hx => hx)
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) 0)

theorem angledHeatPath4_integrable (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (s : ℝ) :
    Integrable (angledHeatPath4 L u m s) :=
  (angledIntegrand_integrable_Ioc L hu huRe m s).swap.integral_prod_left

theorem angledResolventHeat4_integrable (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re) :
    Integrable (angledResolventHeat4 L u m) :=
  (angledIntegrand_integrable_Ioi L hu huRe m hm).swap.integral_prod_left

private theorem angledPath_tested_restrict (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (U : Set ℝ)
    (hI : Integrable (Function.uncurry (angledHeatPathIntegrand4 L u m)) ((volume.restrict U).prod volume))
    (ψ : PAMTorus L → ℂ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x, (∫ t in U, angledHeatPathIntegrand4 L u m t x) * ψ x) =
      ∫ t in U, ∫ x, angledHeatPathIntegrand4 L u m t x * ψ x := by
  let F := fun t x => angledHeatPathIntegrand4 L u m t x * ψ x
  have hF : Integrable (Function.uncurry F) ((volume.restrict U).prod volume) := by
    refine (hI.norm.const_mul C).mono' ?_ ?_
    · exact ((angledHeatPathIntegrand4_joint_measurable L hu huRe m).mul
        (hψ.comp measurable_snd)).aestronglyMeasurable
    · filter_upwards with z
      change ‖angledHeatPathIntegrand4 L u m z.1 z.2 * ψ z.2‖ ≤
        C * ‖angledHeatPathIntegrand4 L u m z.1 z.2‖
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC z.2) (norm_nonneg _)
  calc
    _ = ∫ x, ∫ t in U, F t x := by
      apply integral_congr_ae
      filter_upwards with x
      exact (integral_mul_const (ψ x) _).symm
    _ = _ := (integral_integral_swap hF).symm

/-- A bounded measurable torus test can be moved through the finite angled
heat-path integration. -/
theorem angledHeatPath4_tested_fubini (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (s : ℝ)
    (ψ : PAMTorus L → ℂ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x, angledHeatPath4 L u m s x * ψ x) =
      ∫ t in Ioc (0 : ℝ) s, ∫ x, angledHeatPathIntegrand4 L u m t x * ψ x :=
  angledPath_tested_restrict L hu huRe m _ (angledIntegrand_integrable_Ioc L hu huRe m s) ψ hψ C hC

/-- The same tested Fubini identity for the full angled Laplace path. -/
theorem angledResolventHeat4_tested_fubini (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re)
    (ψ : PAMTorus L → ℂ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x, angledResolventHeat4 L u m x * ψ x) =
      ∫ t in Ioi (0 : ℝ), ∫ x, angledHeatPathIntegrand4 L u m t x * ψ x :=
  angledPath_tested_restrict L hu huRe m _ (angledIntegrand_integrable_Ioi L hu huRe m hm) ψ hψ C hC

private theorem angledIntegrand4_mode (L : ℝ) [Fact (0 < L)] {u : ℂ} (huRe : 0 < u.re)
    (m : ℂ) {t : ℝ} (ht : 0 < t) (k : Grid 4) :
    (∫ x, angledHeatPathIntegrand4 L u m t x * compactTorusCharacter L k x) =
      u * Complex.exp (-(u * (m + (squareSum (periodicFrequency L k) : ℂ))) * (t : ℂ)) := by
  let a := (squareSum (periodicFrequency L k) : ℂ)
  have hθ : 0 < (u * (t : ℂ)).re := by rw [angled_time_re]; positivity
  simp_rw [angledHeatPathIntegrand4, angledTorusHeat4, if_pos ht,
    mul_assoc (u * Complex.exp (-(m * u) * (t : ℂ))), integral_const_mul,
    compactTorusComplexHeat4_fourierMultiplier L hθ k]
  rw [mul_assoc]
  change u * (Complex.exp (-(m * u) * (t : ℂ)) * Complex.exp (-(u * (t : ℂ)) * a)) = _
  rw [← Complex.exp_add]
  congr 2
  ring

/-- Exact Fourier test of the finite angled path, also at a cancelling mass
where an algebraic reciprocal would be undefined. -/
theorem angledHeatPath4_fourierIntegral (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (s : ℝ) (k : Grid 4) :
    (∫ x, angledHeatPath4 L u m s x * compactTorusCharacter L k x) =
      u * ∫ t in Ioc (0 : ℝ) s,
        Complex.exp (-(u * (m + (squareSum (periodicFrequency L k) : ℂ))) * (t : ℂ)) := by
  rw [angledHeatPath4_tested_fubini L hu huRe m s _ (compactTorusCharacter_measurable L k) 1
      (fun x => (compactTorusCharacter_norm L k x).le), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ ht => angledIntegrand4_mode L huRe m ht.1 k)

/-- The finite path multiplier equals its exact integrated Fourier mode. -/
theorem angledHeatPath4_fourierMultiplier (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {s : ℝ} (hs : 0 ≤ s) (k : Grid 4)
    (hMass : m + (squareSum (periodicFrequency L k) : ℂ) ≠ 0) :
    (∫ x, angledHeatPath4 L u m s x * compactTorusCharacter L k x) =
      (1 - Complex.exp (-(u * (m + (squareSum (periodicFrequency L k) : ℂ))) * (s : ℂ))) /
        (m + (squareSum (periodicFrequency L k) : ℂ)) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [angledHeatPath4_fourierIntegral L hu huRe m s k, ← intervalIntegral.integral_of_le hs,
    integral_exp_mul_complex (neg_ne_zero.mpr (mul_ne_zero hu0 hMass)), Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]
  field_simp [hu0, hMass]
  ring

/-- The actual angled Laplace kernel has exactly the free massive resolvent
multiplier of the article. Its Fourier law is independent of the chosen
admissible angle. -/
theorem angledResolventHeat4_fourierMultiplier (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re) (k : Grid 4) :
    (∫ x, angledResolventHeat4 L u m x * compactTorusCharacter L k x) =
      (m + (squareSum (periodicFrequency L k) : ℂ))⁻¹ := by
  let a := m + (squareSum (periodicFrequency L k) : ℂ)
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hMode : 0 < (u * a).re := by
    simp only [a, mul_add, Complex.add_re, mul_comm u m, angled_time_re]
    exact add_pos_of_pos_of_nonneg hm (mul_nonneg huRe.le (squareSum_nonneg _))
  have ha0 : a ≠ 0 := by intro h; simp [h] at hMode
  rw [angledResolventHeat4_tested_fubini L hu huRe m hm _ (compactTorusCharacter_measurable L k) 1
    (fun x => (compactTorusCharacter_norm L k x).le)]
  calc
    _ = u * ∫ t in Ioi (0 : ℝ), Complex.exp (-(u * a) * (t : ℂ)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => angledIntegrand4_mode L huRe m ht k)
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi (show (-(u * a)).re < 0 by simpa using neg_neg_of_pos hMode),
        Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      change u * (-1 / -(u * a)) = a⁻¹
      field_simp [hu0, ha0]

private theorem lintegral_weighted_time_integral_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure ℝ) (ν : Measure X)
    [SFinite μ] [SFinite ν] (f : ℝ → X → E) (w : X → ℝ≥0∞) (hw : Measurable w)
    (hf : Measurable (fun z : ℝ × X => ‖f z.1 z.2‖ₑ)) :
    (∫⁻ x, w x * ‖∫ t, f t x ∂μ‖ₑ ∂ν) ≤ ∫⁻ t, ∫⁻ x, w x * ‖f t x‖ₑ ∂ν ∂μ := by
  have hPoint (x : X) : w x * ‖∫ t, f t x ∂μ‖ₑ ≤ ∫⁻ t, w x * ‖f t x‖ₑ ∂μ := by
    have hfx : Measurable (fun t => ‖f t x‖ₑ) := hf.comp measurable_prodMk_right
    rw [lintegral_const_mul _ hfx]
    exact mul_le_mul_left' (enorm_integral_le_lintegral_enorm (μ := μ) (fun t => f t x)) _
  have hMF : Measurable (fun z : ℝ × X => w z.2 * ‖f z.1 z.2‖ₑ) :=
    (hw.comp measurable_snd).mul hf
  have hSwap : Measurable (fun z : X × ℝ => w z.1 * ‖f z.2 z.1‖ₑ) := hMF.comp measurable_swap
  exact (lintegral_mono hPoint).trans_eq (lintegral_lintegral_swap hSwap.aemeasurable)

set_option maxHeartbeats 600000 in
/-- Uniform unit-time entry bound on the angled path. Its constant depends
on the fixed angular lower bound and weight exponent, and works for all
periods and all masses with nonnegative rotated real part. -/
theorem angledHeatPath4_unit_weighted (P : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u : ℂ}, ‖u‖ = 1 → κ ≤ u.re →
      ∀ m : ℂ, 0 ≤ (m * u).re →
      (∫⁻ x in periodCell L, periodHeatWeight L 1 P x *
        ‖angledHeatPath4 L u m 1 (torusProjection4 L x)‖ₑ) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hHeat⟩ := periodHeat4_weight_moment P
  let bound := κ⁻¹ ^ 2 * (C * (1 + Real.sqrt (1 / κ)) ^ P)
  refine ⟨bound, by dsimp [bound]; positivity, ?_⟩
  intro L hL u hu hku m hm
  let w := periodHeatWeight L 1 P
  let g (t : ℝ) (x : Coordinates 4) := angledHeatPathIntegrand4 L u m t (torusProjection4 L x)
  let F (t : ℝ) (x : Coordinates 4) := w x * ‖g t x‖ₑ
  have hw : Measurable w := periodHeatWeight_measurable L 1 P
  have hg : Measurable (fun z : ℝ × Coordinates 4 => ‖g z.1 z.2‖ₑ) :=
    ((angledHeatPathIntegrand4_joint_measurable L hu (hκ.trans_le hku) m).comp
      (measurable_fst.prodMk ((torusProjection4_measurePreserving L).measurable.comp measurable_snd))).enorm
  letI := periodMeasure4_finite hL.out
  calc
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in periodCell L, F t x :=
      lintegral_weighted_time_integral_le (volume.restrict (Ioc 0 1)) (periodMeasure4 L) g w hw hg
    _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal bound := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      have ht' : 0 < t / κ := div_pos ht.1 hκ
      have hMajor (x : Coordinates 4) :
          ‖g t x‖ₑ ≤ ENNReal.ofReal (κ⁻¹ ^ 2) * periodHeat4 L (t / κ) x := by
        refine (angled_integrand_majorant L hu hκ hku ht.1 m (torusProjection4 L x)).trans ?_
        rw [compactTorusHeat4_projection, periodHeat4Real,
          ENNReal.ofReal_toReal (periodHeat4_finite hL.out ht' _).ne]
        apply mul_le_mul_right' _
        apply ENNReal.ofReal_le_ofReal
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ht.1.le))
          (sq_nonneg κ⁻¹)
      have hSep : Measurable (fun x => w x * periodHeat4 L (t / κ) x) :=
        hw.mul (periodHeat4_measurable L (t / κ))
      calc
        _ ≤ ∫⁻ x in periodCell L, ENNReal.ofReal (κ⁻¹ ^ 2) * (w x * periodHeat4 L (t / κ) x) := by
          apply lintegral_mono
          intro x
          change w x * ‖g t x‖ₑ ≤ ENNReal.ofReal (κ⁻¹ ^ 2) * (w x * periodHeat4 L (t / κ) x)
          rw [mul_left_comm (ENNReal.ofReal (κ⁻¹ ^ 2))]
          exact mul_le_mul_left' (hMajor x) (w x)
        _ = ENNReal.ofReal (κ⁻¹ ^ 2) * (∫⁻ x in periodCell L, w x * periodHeat4 L (t / κ) x) :=
          lintegral_const_mul _ hSep
        _ ≤ ENNReal.ofReal (κ⁻¹ ^ 2) * ENNReal.ofReal (C * (1 + Real.sqrt (t / κ) / 1) ^ P) :=
          mul_le_mul_left' (hHeat hL.out zero_lt_one ht') _
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg κ⁻¹)]
          apply ENNReal.ofReal_le_ofReal
          unfold bound
          have hroot := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht.2 hκ.le)
          simp only [div_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (add_le_add_left hroot 1) P) hC) (sq_nonneg _)
    _ = _ := by simp [Real.volume_Ioc]

private theorem complexHeat4_dilation_real {ε : ℝ} (hε : 0 < ε) (t : ℂ) (z : Coordinates 4) :
    complexHeat4 ((ε : ℂ) ^ 2 * t) (ε • z) = (ε : ℂ)⁻¹ ^ 4 * complexHeat4 t z := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hIt (w : ℂ) : (((ε : ℂ) ^ 2) * w)⁻¹ = (ε : ℂ)⁻¹ ^ 2 * w⁻¹ := by
    rw [mul_inv, ← inv_pow]
  have hCancel : (ε : ℂ) ^ 2 * (ε : ℂ)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hεC, one_pow]
  have hExponent : ((-(squareSum (ε • z) / 4) : ℝ) : ℂ) * (((ε : ℂ) ^ 2) * t)⁻¹ =
      ((-(squareSum z / 4) : ℝ) : ℂ) * t⁻¹ := by
    rw [squareSum_smul, hIt t]
    push_cast
    calc
      _ = ((ε : ℂ) ^ 2 * (ε : ℂ)⁻¹ ^ 2) * (-(↑(squareSum z) / 4) * t⁻¹) := by ring
      _ = _ := by rw [hCancel, one_mul]
  unfold complexHeat4
  rw [hExponent, show ((↑(4 * Real.pi) : ℂ) * ((ε : ℂ) ^ 2 * t)) =
    (ε : ℂ) ^ 2 * ((↑(4 * Real.pi) : ℂ) * t) by ring, hIt (((4 * Real.pi : ℝ) : ℂ) * t)]
  ring

private theorem periodComplexHeat4_dilation_real {L ε : ℝ} (hε : 0 < ε) (t : ℂ) (z : Coordinates 4) :
    periodComplexHeat4 L ((ε : ℂ) ^ 2 * t) (ε • z) =
      (ε : ℂ)⁻¹ ^ 4 * periodComplexHeat4 (L / ε) t z := by
  have hShift (k : Grid 4) : ε • z + gridPoint L k = ε • (z + gridPoint (L / ε) k) := by
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, gridPoint]
    field_simp [hε.ne']
    ring
  unfold periodComplexHeat4
  simp_rw [hShift, complexHeat4_dilation_real hε, tsum_mul_left]

/-- Exact ultraviolet scaling of the actual angled path between the
physical and the rescaled compact torus. At `s = 1` this identifies the
small endpoint path needed by the connected graph bounds. -/
theorem angledHeatPath4_dilation {L ε s : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]
    (hε : 0 < ε) (hs : 0 ≤ s) (u m : ℂ) (z : Coordinates 4) :
    angledHeatPath4 L u m (ε ^ 2 * s) (torusProjection4 L (ε • z)) =
      (ε : ℂ)⁻¹ ^ 2 * angledHeatPath4 (L / ε) u ((ε : ℂ) ^ 2 * m) s
        (torusProjection4 (L / ε) z) := by
  have hScale : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hPoint (a : ℝ) : angledHeatPathIntegrand4 L u m (ε ^ 2 * a) (torusProjection4 L (ε • z)) =
      (ε : ℂ)⁻¹ ^ 4 * angledHeatPathIntegrand4 (L / ε) u ((ε : ℂ) ^ 2 * m) a
        (torusProjection4 (L / ε) z) := by
    by_cases ha : 0 < a
    · have hεa : 0 < ε ^ 2 * a := mul_pos hScale ha
      simp only [angledHeatPathIntegrand4, angledTorusHeat4, if_pos ha, if_pos hεa,
        compactTorusComplexHeat4_projection]
      have hOrder : u * ((ε ^ 2 * a : ℝ) : ℂ) = (ε : ℂ) ^ 2 * (u * (a : ℂ)) := by
        push_cast
        ring
      rw [hOrder, periodComplexHeat4_dilation_real hε]
      have hExponent : -(m * u) * ((ε ^ 2 * a : ℝ) : ℂ) = -(((ε : ℂ) ^ 2 * m) * u) * (a : ℂ) := by
        push_cast
        ring
      rw [hExponent]
      ring
    · have hεa : ¬ 0 < ε ^ 2 * a := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hScale.le (le_of_not_gt ha))
      simp only [angledHeatPathIntegrand4, angledTorusHeat4, if_neg ha, if_neg hεa, mul_zero]
  simp only [angledHeatPath4, ← intervalIntegral.integral_of_le (mul_nonneg hScale.le hs),
    ← intervalIntegral.integral_of_le hs]
  rw [← show ε ^ 2 * (0 : ℝ) = 0 by ring, ← intervalIntegral.smul_integral_comp_mul_left]
  simp_rw [hPoint]
  rw [intervalIntegral.integral_const_mul, Complex.real_smul, Complex.ofReal_pow]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  field_simp [hεC]
  ring

def principalHeatAngle (m : ℂ) : ℂ := Complex.exp (((-m.arg / 2 : ℝ) : ℂ) * Complex.I)

theorem principalHeatAngle_norm (m : ℂ) : ‖principalHeatAngle m‖ = 1 := by
  simp [principalHeatAngle, Complex.norm_exp, Complex.mul_re]

theorem principalHeatAngle_re (m : ℂ) : (principalHeatAngle m).re = Real.cos (m.arg / 2) := by
  simp [principalHeatAngle, Complex.exp_re, Complex.mul_re, Complex.mul_im, neg_div, Real.cos_neg]

theorem principalHeatAngle_rotated_re (m : ℂ) :
    (m * principalHeatAngle m).re = ‖m‖ * Real.cos (m.arg / 2) := by
  have hPolar : ((‖m‖ : ℝ) : ℂ) * Complex.exp ((m.arg : ℂ) * Complex.I) = m :=
    Complex.norm_mul_exp_arg_mul_I m
  calc
    _ = ((((‖m‖ : ℝ) : ℂ) * Complex.exp ((m.arg : ℂ) * Complex.I)) * principalHeatAngle m).re :=
      congrArg (fun z : ℂ => (z * principalHeatAngle m).re) hPolar.symm
    _ = _ := by
      unfold principalHeatAngle
      rw [mul_assoc, ← Complex.exp_add]
      rw [show (m.arg : ℂ) * Complex.I + ((-m.arg / 2 : ℝ) : ℂ) * Complex.I =
        ((m.arg / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp [Complex.mul_re, Complex.mul_im, Complex.exp_re]

/-- A fixed bound on the principal argument gives the uniform two-sided
angular damping used in the angled mass path. -/
theorem principalHeatAngle_sector (m : ℂ) {a α : ℝ} (ha : 0 < a) (hm : a ≤ ‖m‖)
    (harg : |m.arg| ≤ α) (hα : α < Real.pi) :
    0 < Real.cos (α / 2) ∧ Real.cos (α / 2) ≤ (principalHeatAngle m).re ∧
      0 < (m * principalHeatAngle m).re ∧
        a * Real.cos (α / 2) ≤ (m * principalHeatAngle m).re := by
  have hα₀ : 0 ≤ α := (abs_nonneg _).trans harg
  have hcos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlower : Real.cos (α / 2) ≤ Real.cos (m.arg / 2) := by
    rw [← Real.cos_abs (m.arg / 2), abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  have hMass : a * Real.cos (α / 2) ≤ (m * principalHeatAngle m).re := by
    rw [principalHeatAngle_rotated_re]
    exact mul_le_mul hm hlower hcos.le (norm_nonneg _)
  exact ⟨hcos, by rw [principalHeatAngle_re]; exact hlower,
    (mul_pos ha hcos).trans_le hMass, hMass⟩

/-- The paper's slit-sector condition implies a quantitative angular
margin. The point `-‖m‖` lies on the slit and testing the distance at that
point gives the explicit admissible margin `ϑ / 2`. -/
theorem principalHeatAngle_slit_sector (m : ℂ) {a ϑ : ℝ} (ha : 0 < a) (hm : a ≤ ‖m‖)
    (hϑ : 0 < ϑ)
    (hSlit : ϑ * ‖m‖ ≤ Metric.infDist m {z : ℂ | z.re ≤ 0 ∧ z.im = 0}) :
    ϑ / 2 ≤ (principalHeatAngle m).re ∧ a * (ϑ / 2) ≤ (m * principalHeatAngle m).re := by
  let e := Complex.exp (((m.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hα := Complex.abs_arg_le_pi m
  have hcos : 0 ≤ Real.cos (m.arg / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hα).1], by linarith [(abs_le.mp hα).2]⟩
  have hRot : m * principalHeatAngle m = (‖m‖ : ℂ) * e := by
    calc
      _ = ((((‖m‖ : ℝ) : ℂ) * Complex.exp ((m.arg : ℂ) * Complex.I)) * principalHeatAngle m) :=
        congrArg (· * principalHeatAngle m) (Complex.norm_mul_exp_arg_mul_I m).symm
      _ = _ := by
        unfold e principalHeatAngle
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
  have hSum : e + principalHeatAngle m = ((2 * Real.cos (m.arg / 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [e, principalHeatAngle, Complex.add_re, Complex.exp_re, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, mul_one, sub_zero, add_zero, Real.exp_zero, one_mul, neg_div,
        Real.cos_neg, two_mul]
    · simp only [e, principalHeatAngle, Complex.add_im, Complex.exp_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, mul_one, sub_zero, add_zero, Real.exp_zero, one_mul, neg_div,
        Real.sin_neg, add_neg_cancel]
  have hNorm : ‖m + (‖m‖ : ℂ)‖ = 2 * ‖m‖ * Real.cos (m.arg / 2) := by
    calc
      _ = ‖(m + (‖m‖ : ℂ)) * principalHeatAngle m‖ := by rw [norm_mul, principalHeatAngle_norm, mul_one]
      _ = ‖(‖m‖ : ℂ) * (e + principalHeatAngle m)‖ := by rw [add_mul, hRot, ← mul_add]
      _ = _ := by
        rw [hSum, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg m), Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.cos (m.arg / 2))]
        ring
  have hPoint : (-(‖m‖ : ℂ)) ∈ {z : ℂ | z.re ≤ 0 ∧ z.im = 0} := by
    simp [norm_nonneg]
  have hFar := hSlit.trans (Metric.infDist_le_dist_of_mem hPoint)
  rw [dist_eq_norm, sub_neg_eq_add, hNorm] at hFar
  have hPos : 0 < ‖m‖ := ha.trans_le hm
  have hProd : ϑ * ‖m‖ ≤ (2 * Real.cos (m.arg / 2)) * ‖m‖ := by linarith only [hFar]
  have hMargin : ϑ / 2 ≤ Real.cos (m.arg / 2) := by linarith [le_of_mul_le_mul_right hProd hPos]
  refine ⟨by rw [principalHeatAngle_re]; exact hMargin, ?_⟩
  rw [principalHeatAngle_rotated_re]
  exact mul_le_mul hm hMargin (by positivity) (norm_nonneg _)

theorem angledTorusHeat4_one (L : ℝ) [Fact (0 < L)] {t : ℝ} (ht : 0 < t)
    (x : PAMTorus L) : angledTorusHeat4 L 1 t x = (compactTorusHeat4 L t x : ℂ) := by
  rw [angledTorusHeat4, if_pos ht, one_mul, compactTorusComplexHeat4, periodComplexHeat4_ofReal]
  rfl

theorem angledHeatPath4_one (L : ℝ) [Fact (0 < L)] (m : ℂ) (s : ℝ) (x : PAMTorus L) :
    angledHeatPath4 L 1 m s x = heatPath4 L m s x := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change angledHeatPathIntegrand4 L 1 m t x = heatPathIntegrand4 L m t x
  rw [angledHeatPathIntegrand4, angledTorusHeat4_one L ht.1, heatPathIntegrand4, mul_one, one_mul]

/-- Two admissible heat rays give the same physical resolvent on every
    finite trigonometric test, since each mode has the same multiplier. -/
theorem angledResolventHeat4_finiteFourierTest_eq (L : ℝ) [Fact (0 < L)] {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huRe : 0 < u.re) (hvRe : 0 < v.re)
    (m : ℂ) (hmu : 0 < (m * u).re) (hmv : 0 < (m * v).re)
    (S : Finset (Grid 4)) (a : Grid 4 → ℂ) :
    (∫ x, angledResolventHeat4 L u m x * ∑ k ∈ S, a k * compactTorusCharacter L k x) =
    ∫ x, angledResolventHeat4 L v m x * ∑ k ∈ S, a k * compactTorusCharacter L k x := by
  have hSum {G : PAMTorus L → ℂ} (hG : Integrable G) :
      (∫ x, G x * ∑ k ∈ S, a k * compactTorusCharacter L k x) =
        ∑ k ∈ S, a k * ∫ x, G x * compactTorusCharacter L k x := by
    have hProd (k : Grid 4) : Integrable (fun x => a k * (G x * compactTorusCharacter L k x)) := by
      apply (hG.norm.const_mul ‖a k‖).mono'
      · exact (hG.aestronglyMeasurable.mul (compactTorusCharacter_measurable L k).aestronglyMeasurable).const_mul _
      · exact .of_forall fun x => by simp [norm_mul, compactTorusCharacter_norm]
    simp_rw [Finset.mul_sum, mul_left_comm (G _) (a _)]
    rw [integral_finset_sum _ (fun k _ => hProd k)]
    simp_rw [integral_const_mul]
  rw [hSum (angledResolventHeat4_integrable L hu huRe m hmu),
    hSum (angledResolventHeat4_integrable L hv hvRe m hmv)]
  simp_rw [angledResolventHeat4_fourierMultiplier L hu huRe m hmu,
    angledResolventHeat4_fourierMultiplier L hv hvRe m hmv]

end PAM4D
