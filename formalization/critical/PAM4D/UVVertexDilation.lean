import PAM4D.TorusUVDilation
import PAM4D.WilsonSplitEndpointDensity

/-!
# Exact microscopic rescaling of the physical vertex
-/

open Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)

def torusUVFunctionPullback (L ε : ℝ) [Fact (0 < L)] [Fact (0 < L/ε)] :
    C(PAMTorus L,ℂ) ≃ₗ[ℂ] C(PAMTorus (L/ε),ℂ) where
  toFun f := f.comp ⟨torusUVDilation L ε,(torusUVDilation L ε).continuous⟩
  invFun f := f.comp ⟨(torusUVDilation L ε).symm,(torusUVDilation L ε).symm.continuous⟩
  left_inv f := by ext x; exact congrArg f ((torusUVDilation L ε).apply_symm_apply x)
  right_inv f := by ext x; exact congrArg f ((torusUVDilation L ε).symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem torusUVFunctionPullback_apply (f : C(T,ℂ)) (x : U) :
    torusUVFunctionPullback L ε f x = f (torusUVDilation L ε x) := rfl

theorem torusUVFunctionPullback_convolution (hε : 0 < ε) {a : ℂ}
    {K : T → ℂ} {K' : U → ℂ} (hKM : Measurable K) (hK : Integrable K) (hK' : Integrable K')
    (hScale : ∀ x, K (torusUVDilation L ε x) = a * K' x) (f : C(T,ℂ)) :
    torusUVFunctionPullback L ε (uvBoundedConvolution volume K hK f) =
      (((ε : ℂ) ^ 4) * a) • uvBoundedConvolution volume K' hK' (torusUVFunctionPullback L ε f) := by
  ext x
  let e := torusUVDilation L ε
  let H (z : T) := K z * f (e x - z)
  have hH : StronglyMeasurable H := hKM.stronglyMeasurable.mul
    (f.continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable
  change (∫ z, H z) = ((ε : ℂ) ^ 4 * a) * ∫ z : U, K' z * f (e (x-z))
  rw [torusUVDilation_haarIntegral hε hH, Complex.real_smul, Complex.ofReal_pow]
  have h : (fun z : U ↦ H (e z)) = fun z ↦ a * (K' z * f (e (x-z))) := by
    funext z
    dsimp only [H,e]
    rw [hScale z, torusUVDilation_sub, mul_assoc]
  rw [h, integral_const_mul, mul_assoc]

theorem torusUVFunctionPullback_green (hε : 0 < ε) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {s : ℝ} (hs : 0 ≤ s) (f : C(T,ℂ)) :
    torusUVFunctionPullback L ε (angledConvolutionPath4 L hu huRe m (ε ^ 2 * s) f) =
      ((ε : ℂ) ^ 2) • angledConvolutionPath4 (L/ε) hu huRe ((ε : ℂ) ^ 2 * m) s (torusUVFunctionPullback L ε f) := by
  have h := torusUVFunctionPullback_convolution hε
    (angledHeatPath4_measurable L hu huRe m (ε ^ 2*s))
    (angledHeatPath4_integrable L hu huRe m (ε ^ 2*s))
    (angledHeatPath4_integrable (L/ε) hu huRe ((ε:ℂ)^2*m) s)
    (torusUVDilation_angledHeatPath hε hs u m) f
  rw [show (ε:ℂ)^4 * (ε:ℂ)⁻¹ ^ 2 = (ε:ℂ)^2 by
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
    ring] at h
  exact h

theorem torusUVFunctionPullback_heat (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (f : C(T,ℂ)) :
    torusUVFunctionPullback L ε (uvBoundedComplexHeatConvolution L ((ε^2*s : ℝ) : ℂ)
      (mul_pos (sq_pos_of_pos hε) hs) f) =
      uvBoundedComplexHeatConvolution (L/ε) (s : ℂ) hs (torusUVFunctionPullback L ε f) := by
  let hτ : 0 < ε ^ 2 * s := mul_pos (sq_pos_of_pos hε) hs
  rw [uvBoundedComplexHeatConvolution_real_time hτ, uvBoundedComplexHeatConvolution_real_time hs]
  have h := torusUVFunctionPullback_convolution hε
    (wilsonEndpointHeatProfile (L := L) hτ).continuous.measurable
    (wilsonEndpointHeatProfile_integrable (L := L) hτ) (wilsonEndpointHeatProfile_integrable (L := L/ε) hs)
    (a := (ε:ℂ)⁻¹^4) (fun x ↦ by
      change (compactTorusHeat4 L (ε^2*s) (torusUVDilation L ε x) : ℂ) =
        (ε:ℂ)⁻¹^4 * (compactTorusHeat4 (L/ε) s x : ℂ)
      exact_mod_cast torusUVDilation_heat hε s x) f
  rw [← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_pow, one_smul] at h
  exact h

set_option maxHeartbeats 650000 in
theorem torusUVFunctionPullback_heatProfile (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (y : U) :
    torusUVFunctionPullback L ε (uvArityRightHeatProfile4 (L := L) (δ := ε ^ 2 * s)
      (mul_pos (sq_pos_of_pos hε) hs) (torusUVDilation L ε y)) =
      ((ε : ℂ)⁻¹ ^ 4) • uvArityRightHeatProfile4 (L := L/ε) (δ := s) hs y := by
  ext x
  change (compactTorusHeat4 L (ε^2*s) (torusUVDilation L ε y - torusUVDilation L ε x) : ℂ) =
    (ε : ℂ)⁻¹ ^ 4 * (compactTorusHeat4 (L/ε) s (y-x) : ℂ)
  rw [← torusUVDilation_sub]
  exact_mod_cast torusUVDilation_heat hε s (y-x)

theorem finiteVertex_smul_balanced {R : Type*} [Ring R] [Algebra ℂ R] (N : ℕ) {a : ℂ} (ha : a ≠ 0) (V K : R) :
    finiteVertex N (a • V) (a⁻¹ • K) = a • finiteVertex N V K := by
  unfold finiteVertex
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ha, one_smul]

end PAM4D
