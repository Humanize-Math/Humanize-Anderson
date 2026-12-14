import PAM4D.TorusUVDilation
import PAM4D.NoiseCoupling
import PAM4D.NoiseLinear
import PAM4D.NoisePhysicalScaling

/-!
# Same-noise microscopic rescaling on the physical torus
-/

open Function Filter MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)
local notation "μ" => (volume : Measure (PAMTorus (L/ε)))
local notation "ν" => (volume : Measure (PAMTorus L))

private theorem torusUVDilation_inverse_preserving (hε : 0 < ε) :
    MeasurePreserving (torusUVDilation L ε).symm ν (ENNReal.ofReal (ε ^ 4) • μ) := by
  let e := (torusUVDilation L ε).toMeasurableEquiv
  have h : MeasurePreserving e (ENNReal.ofReal (ε^4) • μ) ν := torusUVDilation_measurePreserving hε
  exact h.symm

private theorem uvDilationNoise_memLp (hε : 0 < ε) (f : Lp ℝ 2 μ) :
    MemLp (fun x : T ↦ ε⁻¹ ^ 2 * f ((torusUVDilation L ε).symm x)) 2 ν := by
  have h := (Lp.memLp f).smul_measure (c := ENNReal.ofReal (ε ^ 4)) ENNReal.ofReal_ne_top
  exact ((h.comp_measurePreserving (torusUVDilation_inverse_preserving hε)).const_smul (ε⁻¹ ^ 2))
  
private def uvDilationNoiseL2Value (hε : 0 < ε) (f : Lp ℝ 2 μ) : Lp ℝ 2 ν :=
  (uvDilationNoise_memLp hε f).toLp _

private theorem uvDilationNoiseL2Value_ae (hε : 0 < ε) (f : Lp ℝ 2 μ) :
    ⇑(uvDilationNoiseL2Value hε f) =ᵐ[ν] fun x : T ↦ ε⁻¹ ^ 2 * f ((torusUVDilation L ε).symm x) :=
  (uvDilationNoise_memLp hε f).coeFn_toLp

private theorem torusUVDilation_ae_inverse {p : U → Prop} (hε : 0 < ε) (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂ν, p ((torusUVDilation L ε).symm x) :=
  (torusUVDilation_inverse_preserving hε).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure hp _)

def uvDilationNoiseL2Embedding (hε : 0 < ε) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν where
  toFun := uvDilationNoiseL2Value hε
  map_add' f g := by
    apply Lp.ext
    filter_upwards [uvDilationNoiseL2Value_ae hε (f+g), uvDilationNoiseL2Value_ae hε f, uvDilationNoiseL2Value_ae hε g,
      Lp.coeFn_add (uvDilationNoiseL2Value hε f) (uvDilationNoiseL2Value hε g),
      torusUVDilation_ae_inverse hε (Lp.coeFn_add f g)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [uvDilationNoiseL2Value_ae hε (c • f), uvDilationNoiseL2Value_ae hε f,
      Lp.coeFn_smul c (uvDilationNoiseL2Value hε f), torusUVDilation_ae_inverse hε (Lp.coeFn_smul c f)]
      with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₂,h₃,h₄,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  norm_map' f := by
    let e := (torusUVDilation L ε).symm
    change ‖uvDilationNoiseL2Value hε f‖ = ‖f‖
    rw [uvDilationNoiseL2Value,Lp.norm_toLp, Lp.norm_def]
    have h₁ : (fun x : T ↦ ε⁻¹ ^ 2 * f (e x)) = ε⁻¹ ^ 2 • (f ∘ e) := rfl
    rw [h₁, eLpNorm_const_smul, eLpNorm_comp_measurePreserving
      ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
      (torusUVDilation_inverse_preserving (L := L) hε),
      eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    change (‖ε⁻¹ ^ 2‖ₑ * ((ENNReal.ofReal (ε ^ 4) ^ (1 / (2 : ℝ≥0∞)).toReal) *
      eLpNorm f 2 μ)).toReal = (eLpNorm f 2 μ).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (ε⁻¹))]
    have hPow : ((ENNReal.ofReal (ε ^ 4)) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = ε ^ 2 := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)]
      norm_num
      rw [show (ε^4 : ℝ) = (ε^2)^2 by ring, ← Real.sqrt_eq_rpow, Real.sqrt_sq (sq_nonneg _)]
    rw [hPow, ENNReal.toReal_ofReal (sq_nonneg _), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]

def uvDilationWhiteNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hε : 0 < ε) (W : WhiteNoiseLaw ν P) : WhiteNoiseLaw μ P :=
  W.comapIsometry (uvDilationNoiseL2Embedding hε)

abbrev uvDilationRealMollifier := realMollifierDilation4

theorem realMollifierDilation4_continuous (ε : ℝ) {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) :
    Continuous (realMollifierDilation4 ε φ) :=
  continuous_const.mul (hφ.comp (continuous_id.const_smul _))

theorem realMollifierDilation4_hasCompactSupport {ε : ℝ} (hε : 0 < ε)
    {φ : Coordinates 4 → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (realMollifierDilation4 ε φ) :=
  (hφ.comp_homeomorph (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))).mul_left

theorem torusUVDilation_realMollifier (hε : 0 < ε) (φ : Coordinates 4 → ℝ) (x : U) :
    torusRealMollifier L (uvDilationRealMollifier ε φ) (torusUVDilation L ε x) =
      ε⁻¹ ^ 4 * torusRealMollifier (L/ε) φ x := by
  have hφ : (fun z ↦ (uvDilationRealMollifier ε φ z : ℂ)) = mollifierDilation4 ε (fun z ↦ (φ z : ℂ)) := by
    funext z
    simp [uvDilationRealMollifier, realMollifierDilation4, mollifierDilation4]
  rw [← torusProjection4_representative (L/ε) x, torusUVDilation_apply_projection hε]
  apply Complex.ofReal_injective
  push_cast
  rw [torusRealMollifier_cast, torusRealMollifier_cast, hφ, torusPeriodizedMollifier_projection,
    torusPeriodizedMollifier_projection]
  exact mollifierPeriodize_dilation4 hε _ _

theorem uvDilationNoiseL2Embedding_mollifier (hε : 0 < ε) (φ : Coordinates 4 → ℝ) {B B' : ℝ}
    (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
    (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
    (hM' : Measurable (torusRealMollifier (L/ε) φ))
    (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B') (x : U) :
    uvDilationNoiseL2Embedding hε (mollifierNoiseTest hM' hB' x) =
      ε ^ 2 • mollifierNoiseTest hM hB (torusUVDilation L ε x) := by
  let e := torusUVDilation L ε
  let f := mollifierNoiseTest hM' hB' x
  let g := mollifierNoiseTest hM hB (e x)
  apply Lp.ext
  have h₁ := uvDilationNoiseL2Value_ae hε f
  have h₂ := torusUVDilation_ae_inverse hε (mollifierNoiseTest_coeFn hM' hB' x)
  have h₃ := mollifierNoiseTest_coeFn hM hB (e x)
  have h₄ := Lp.coeFn_smul (ε ^ 2) g
  filter_upwards [h₁,h₂,h₃,h₄] with z h₁ h₂ h₃ h₄
  change uvDilationNoiseL2Value hε f z = (ε ^ 2 • g) z
  rw [h₁, h₄, Pi.smul_apply, smul_eq_mul]
  change f (e.symm z) = torusRealMollifier (L/ε) φ (x - e.symm z) at h₂
  change g z = torusRealMollifier L (uvDilationRealMollifier ε φ) (e x-z) at h₃
  rw [h₂,h₃]
  have hSub : e x-z = e (x-e.symm z) := by
    rw [torusUVDilation_sub, e.apply_symm_apply]
  rw [hSub, torusUVDilation_realMollifier hε, ← mul_assoc]
  have hS : ε ^ 2 * ε⁻¹ ^ 4 = ε⁻¹ ^ 2 := by field_simp [hε.ne']; ring
  rw [hS]

theorem uvDilationNoise_ae_evaluate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hε : 0 < ε) (W : WhiteNoiseLaw ν P) (φ : Coordinates 4 → ℝ) {B B' : ℝ}
    (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
    (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
    (hM' : Measurable (torusRealMollifier (L/ε) φ))
    (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B') (x : U) :
    (fun ω ↦ ε ^ 2 * W.evaluate (mollifierNoiseTest hM hB (torusUVDilation L ε x)) ω) =ᵐ[P]
      (uvDilationWhiteNoise hε W).evaluate (mollifierNoiseTest hM' hB' x) := by
  let g := mollifierNoiseTest hM hB (torusUVDilation L ε x)
  change _ =ᵐ[P] W.evaluate (uvDilationNoiseL2Embedding hε (mollifierNoiseTest hM' hB' x))
  rw [uvDilationNoiseL2Embedding_mollifier hε φ hM hB hM' hB']
  simpa only [Finset.sum_singleton] using W.ae_evaluate_finset_smul ({0} : Finset ℕ) (fun _ ↦ ε ^ 2) (fun _ ↦ g)

end PAM4D
