import PAM4D.WilsonSplitEndpointDensity
import PAM4D.UVStochasticBareMassTest
import PAM4D.TaggedStochasticFourier

/-!
# Actual endpoint integration of the frozen-radius Wilson coefficient
-/

open Filter Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem uvBoundedComplexHeatConvolution_real_integral {t : ℝ} (ht : 0 < t)
    (f : C(PAMTorus L, ℂ)) : (∫ x, uvBoundedComplexHeatConvolution L (t : ℂ) ht f x) = ∫ x, f x := by
  rw [uvBoundedComplexHeatConvolution_real_time ht]
  let T := PAMTorus L
  let h (z : T) : ℂ := wilsonEndpointHeatProfile ht z
  let F (z : T × T) := h z.2 * f (z.1 - z.2)
  have hCont : Continuous F := ((wilsonEndpointHeatProfile ht).continuous.comp continuous_snd).mul
    (f.continuous.comp (continuous_fst.sub continuous_snd))
  have hI : Integrable F ((volume : Measure T).prod volume) :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x : T, ∫ y : T, F (x,y)) = _
  rw [integral_integral_swap hI]
  have hFib (y : T) : (∫ x : T, F (x,y)) = h y * ∫ x : T, f x := by
    change (∫ x : T, h y * f (x - y)) = _
    simp only [integral_const_mul, sub_eq_add_neg]
    exact congrArg (h y * ·) (integral_add_right_eq_self (f : T → ℂ) (-y))
  simp_rw [hFib]
  have hMass : (∫ y : T, h y) = 1 := by
    change (∫ y : T, (compactTorusHeat4 L t y : ℂ)) = 1
    rw [integral_complex_ofReal, compactTorusHeat4_mass L ht, Complex.ofReal_one]
  rw [integral_mul_const, hMass, one_mul]

/-- Integrating both exterior endpoints of the actual frozen-radius
coefficient gives the unsmoothed constant operator test at every fixed
sample. The two endpoint heat factors preserve their independent masses. -/
theorem wilsonSmoothedVertexEndpoint_integral_zero {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ) (A : C(PAMTorus L, ℂ)) :
    (∫ x, ∫ y, wilsonSmoothedVertexEndpoint hu huRe m G Q M n ht s A x y) =
      ∫ x, ((finiteVertex (M + 1) (uvBoundedPotential A G Q)
        (C (angledConvolutionPath4 L hu huRe m s))).coeff n (1 : C(PAMTorus L, ℂ))) x := by
  let T := PAMTorus L
  let K := angledConvolutionPath4 L hu huRe m s
  let V := (finiteVertex (M + 1) (uvBoundedPotential A G Q) (C K)).coeff n
  let F := uvArityRightHeatProfile4 (L := L) ht
  let S := uvBoundedComplexHeatConvolution L (t : ℂ) ht
  have hFI : Integrable F := (uvArityRightHeatProfile4_continuous ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hRight (x : T) : (∫ y, wilsonSmoothedVertexEndpoint hu huRe m G Q M n ht s A x y) = S (V 1) x := by
    let b := (ContinuousMap.evalCLM ℂ x).comp (S.comp V)
    change (∫ y, b (F y)) = b 1
    rw [b.integral_comp_comm hFI, uvArityRightHeatProfile4_integral ht]
  simp_rw [hRight]
  exact uvBoundedComplexHeatConvolution_real_integral ht (V 1)

/-- The sampled Wilson coefficient is jointly continuous in its two fixed
exterior endpoints, so its double integral uses the actual product Haar
measure. -/
theorem wilsonSmoothedVertexEndpoint_prod_integral_zero {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ) (A : C(PAMTorus L, ℂ)) :
    (∫ p : PAMTorus L × PAMTorus L, wilsonSmoothedVertexEndpoint hu huRe m G Q M n ht s A p.1 p.2
      ∂(volume.prod volume)) =
      ∫ x, ((finiteVertex (M + 1) (uvBoundedPotential A G Q)
        (C (angledConvolutionPath4 L hu huRe m s))).coeff n (1 : C(PAMTorus L, ℂ))) x := by
  let T := PAMTorus L
  let K := angledConvolutionPath4 L hu huRe m s
  let V := (finiteVertex (M + 1) (uvBoundedPotential A G Q) (C K)).coeff n
  let F := uvArityRightHeatProfile4 (L := L) ht
  let S := uvBoundedComplexHeatConvolution L (t : ℂ) ht
  have hEval : Continuous (fun z : C(T, ℂ) × T => z.1 z.2) := continuous_eval
  have hCont : Continuous (fun p : T × T => S (V (F p.2)) p.1) :=
    hEval.comp
      (((S.continuous.comp (V.continuous.comp (uvArityRightHeatProfile4_continuous ht))).comp continuous_snd).prodMk
        continuous_fst)
  have hI : Integrable (fun p : T × T => S (V (F p.2)) p.1) ((volume : Measure T).prod volume) :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ p : T × T, S (V (F p.2)) p.1 ∂(volume.prod volume)) = _
  rw [integral_prod _ hI]
  exact wilsonSmoothedVertexEndpoint_integral_zero hu huRe m G Q M n ht s A

end PAM4D
