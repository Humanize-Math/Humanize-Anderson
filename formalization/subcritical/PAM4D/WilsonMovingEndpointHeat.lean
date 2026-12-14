import PAM4D.WilsonSplitEndpointDensity

/-!
# Exact changes of the heat radius at the physical vertex endpoints
-/

open Function MeasureTheory Polynomial
open scoped ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

local instance wilsonMovingHaarNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

theorem wilsonEndpointRightHeat_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (uvArityRightHeatProfile4 (L := L) ha) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : T × T ↦ (compactTorusHeat4 L a (p.1 - p.2) : ℂ))
  exact Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous ha).comp
    (continuous_fst.sub continuous_snd))

theorem wilsonEndpointRightHeat_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : T) :
    Integrable (fun ζ : T ↦ (compactTorusHeat4 L a (y - ζ) : ℂ) • uvArityRightHeatProfile4 hb ζ) := by
  have hC : Continuous (fun ζ : T ↦ (compactTorusHeat4 L a (y - ζ) : ℂ) • uvArityRightHeatProfile4 hb ζ) :=
    (Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous ha).comp
      (continuous_const.sub continuous_id))).smul (wilsonEndpointRightHeat_continuous hb)
  exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem wilsonEndpointRightHeat_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : T) :
    (∫ ζ : T, (compactTorusHeat4 L a (y - ζ) : ℂ) • uvArityRightHeatProfile4 hb ζ) =
      uvArityRightHeatProfile4 (add_pos ha hb) y := by
  ext x
  rw [ContinuousMap.integral_apply (wilsonEndpointRightHeat_integrable ha hb y)]
  change (∫ ζ : T, (compactTorusHeat4 L a (y - ζ) : ℂ) * (compactTorusHeat4 L b (ζ - x) : ℂ)) =
    (compactTorusHeat4 L (a + b) (y - x) : ℂ)
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, compactTorusHeat4_semigroup L ha hb]

theorem uvBoundedComplexHeatConvolution_real_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : C(T, ℂ)) :
    uvBoundedComplexHeatConvolution L ((a + b : ℝ) : ℂ) (add_pos ha hb) f =
      uvBoundedComplexHeatConvolution L (a : ℂ) ha (uvBoundedComplexHeatConvolution L (b : ℂ) hb f) := by
  have h := uvComplexHeatConvolution_semigroup L (a := (a : ℂ)) (b := (b : ℂ)) ha hb f
  ext x
  have hx := congrArg (fun g : C(T, ℂ) ↦ g x) h
  let g := uvBoundedComplexHeatConvolution L (a : ℂ) ha (uvBoundedComplexHeatConvolution L (b : ℂ) hb f)
  change g x = ∫ y, compactTorusComplexHeat4 L ((a : ℂ) + (b : ℂ)) y * f (x - y) at hx
  change (∫ y, compactTorusComplexHeat4 L ((a + b : ℝ) : ℂ) y * f (x - y)) = g x
  simpa only [Complex.ofReal_add] using hx.symm

set_option maxHeartbeats 600000 in
/-- Applying the extra heat step on both surviving exterior endpoints
updates the sampled physical density from heat time (b) to (a+b),
with the actual finite operator coefficient kept fixed. -/
theorem wilsonSmoothedVertexEndpoint_heatTransport {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (cut : ℝ)
    (A : C(T, ℂ)) (x y : T) :
    wilsonSmoothedVertexEndpoint hu huRe m G Q M n (add_pos ha hb) cut A x y =
      ∫ η : T, (compactTorusHeat4 L a (x - η) : ℂ) * ∫ ζ : T,
        (compactTorusHeat4 L a (y - ζ) : ℂ) * wilsonSmoothedVertexEndpoint hu huRe m G Q M n hb cut A η ζ := by
  let V := (finiteVertex (M + 1) (uvBoundedPotential A G Q)
    (C (angledConvolutionPath4 L hu huRe m cut))).coeff n
  let Sa := uvBoundedComplexHeatConvolution L (a : ℂ) ha
  let Sb := uvBoundedComplexHeatConvolution L (b : ℂ) hb
  let H (z : T) : ℂ := compactTorusHeat4 L a z
  let f (z : T) : C(T, ℂ) := uvArityRightHeatProfile4 hb z
  change uvBoundedComplexHeatConvolution L ((a + b : ℝ) : ℂ) (add_pos ha hb)
      (V (uvArityRightHeatProfile4 (add_pos ha hb) y)) x =
    ∫ η : T, H (x - η) * ∫ ζ : T, H (y - ζ) * Sb (V (f ζ)) η
  rw [uvBoundedComplexHeatConvolution_real_semigroup ha hb, ← wilsonEndpointRightHeat_semigroup ha hb y,
    uvBoundedComplexHeatConvolution_real_time ha]
  change uvConvolution volume H (wilsonEndpointHeatProfile_integrable ha)
    (Sb (V (∫ ζ : T, H (y - ζ) • f ζ))) x = _
  rw [uvConvolution_kernel_form]
  apply integral_congr_ae
  refine .of_forall fun η ↦ ?_
  let D := (ContinuousMap.evalCLM ℂ η).comp (Sb.comp V)
  have hEq := D.integral_comp_comm (wilsonEndpointRightHeat_integrable ha hb y)
  change (∫ ζ : T, D (H (y - ζ) • f ζ)) = D (∫ ζ : T, H (y - ζ) • f ζ) at hEq
  exact congrArg (H (x - η) * ·) (by
    simpa only [map_smul, smul_eq_mul, D, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply] using hEq.symm)

end PAM4D
