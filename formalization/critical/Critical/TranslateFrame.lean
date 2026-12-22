import Critical.ShortTest
import FixedMass.ScreeningTranslate

/-!
# Parseval for actual translated tests on the unit torus

The correlation map sends each Fourier mode to the same mode times the
conjugate of the corresponding test coefficient. We prove this first for
the continuous representative and then use the unitary Fourier expansion
in L². No pointwise expansion of an L² vector is needed.
-/

noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 600000

def haar : ProbabilityMeasure UnitTorus := ⟨volume,inferInstance⟩

private abbrev E := torusOperatorFourierBasis 1

private def continuousPair (f : UnitTorusL2) : UnitTorusL2 →L[ℂ] C(UnitTorus,ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun u => ⟨fun z => ⟪torusTranslationIsometry z f,u⟫_ℂ,
         (continuous_unitTorusTranslation f).inner continuous_const⟩
       map_add' := by
         intro u v
         ext z
         exact inner_add_right (𝕜 := ℂ) (torusTranslationIsometry z f) u v
       map_smul' := by
         intro c u
         ext z
         exact inner_smul_right (torusTranslationIsometry z f) u c } :
           UnitTorusL2 →ₗ[ℂ] C(UnitTorus,ℂ))
    ‖f‖ (fun u => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      exact (norm_inner_le_norm (𝕜 := ℂ) (torusTranslationIsometry z f) u).trans_eq
        (by rw [LinearIsometryEquiv.norm_map]))

/-- Correlation of the translated test with an arbitrary vector. -/
def correlation (f : UnitTorusL2) : UnitTorusOperator :=
  (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ).comp (continuousPair f)

theorem correlation_ae (f u : UnitTorusL2) :
    ⇑(correlation f u) =ᵐ[volume] fun z => ⟪torusTranslationIsometry z f,u⟫_ℂ :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) (continuousPair f u)

private theorem character (z : UnitTorus) (k : Grid 4) :
    compactTorusCharacter 1 k (-z) = torusOperatorModeFn 1 k z := by
  have h := torusOperatorModeFn_sub k (0 : UnitTorus) (-z)
  have he : torusOperatorModeFn 1 k 0 = 1 := by simp [torusOperatorModeFn]
  rw [zero_sub,neg_neg,he,one_mul] at h
  exact h.symm

theorem translate_mode (f : UnitTorusL2) (z : UnitTorus) (k : Grid 4) :
    ⟪torusTranslationIsometry z f,torusOperatorMode 1 k⟫_ℂ =
      conj (E.repr f k) * torusOperatorModeFn 1 k z := by
  let T := torusTranslationIsometry z
  have h := T.inner_map_map f (T.symm (torusOperatorMode 1 k))
  rw [T.apply_symm_apply] at h
  refine h.trans ?_
  unfold T E
  rw [torusTranslationIsometry_symm,torusTranslationIsometry_mode,inner_smul_right,
    character,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,inner_conj_symm,
    mul_comm]

theorem correlation_mode (f : UnitTorusL2) (k : Grid 4) :
    correlation f (E k) = conj (E.repr f k) • E k := by
  apply Lp.ext
  filter_upwards [correlation_ae f (E k),Lp.coeFn_smul (conj (E.repr f k)) (E k),
    torusOperatorMode_coe (L := 1) k] with z h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul,show E k = torusOperatorMode 1 k from
    torusOperatorFourierBasis_apply k,h₃,translate_mode]

theorem correlation_repr (f u : UnitTorusL2) (k : Grid 4) :
    E.repr (correlation f u) k = conj (E.repr f k) * E.repr u k := by
  let T := (innerSL ℂ (E k)).comp (correlation f)
  have h := ((E.hasSum_repr u).mapL T).tsum_eq
  rw [HilbertBasis.repr_apply_apply]
  change T u = _
  rw [← h,tsum_eq_single k]
  · simp only [map_smul,T,ContinuousLinearMap.comp_apply,correlation_mode,innerSL_apply,
      inner_smul_right,smul_eq_mul]
    rw [inner_self_eq_norm_sq_to_K,E.orthonormal.norm_eq_one,RCLike.ofReal_one,
      one_pow,mul_one,mul_comm]
  · intro j hj
    simp only [map_smul,T,ContinuousLinearMap.comp_apply,correlation_mode,innerSL_apply,
      inner_smul_right,smul_eq_mul,E.orthonormal.inner_eq_zero hj.symm,mul_zero]

private theorem parseval_l2 (u : UnitTorusL2) :
    ‖u‖^2 = ∑' k : Grid 4, ‖E.repr u k‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (E.repr u)

theorem translate_parseval (f u : UnitTorusL2) :
    (∫ z, ‖⟪torusTranslationIsometry z f,u⟫_ℂ‖^2) =
      ∑' k : Grid 4, ‖(torusOperatorFourierBasis 1).repr f k‖^2 *
        ‖(torusOperatorFourierBasis 1).repr u k‖^2 := by
  have he : (∫ z, ‖⟪torusTranslationIsometry z f,u⟫_ℂ‖^2) = ‖correlation f u‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,
      ← integral_re (L2.integrable_inner (correlation f u) (correlation f u))]
    apply integral_congr_ae
    filter_upwards [correlation_ae f u] with z hz
    rw [← hz]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [he,parseval_l2]
  refine tsum_congr fun k => ?_
  rw [correlation_repr,norm_mul,Complex.norm_conj,mul_pow]

theorem translate_frame (f : UnitTorusL2) {B w : ℝ}
    (hf : ∀ k, ‖(torusOperatorFourierBasis 1).repr f k‖^2 ≤ B*w^4) (u : UnitTorusL2) :
    Integrable (fun z => ‖⟪torusTranslationIsometry z f,u⟫_ℂ‖^2) ∧
    (∫ z, ‖⟪torusTranslationIsometry z f,u⟫_ℂ‖^2) ≤ B*w^4*‖u‖^2 := by
  refine ⟨?_,?_⟩
  · exact (((continuous_unitTorusTranslation f).inner (continuous_const (y := u))).norm.pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hs : Summable (fun k : Grid 4 => ‖E.repr u k‖^2) := by
      simpa using (lp.memℓp (E.repr u)).summable (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)
    rw [translate_parseval,parseval_l2 u,← hs.tsum_mul_left]
    have hb (k : Grid 4) : ‖E.repr f k‖^2 * ‖E.repr u k‖^2 ≤ B*w^4*‖E.repr u k‖^2 :=
      mul_le_mul_of_nonneg_right (hf _) (sq_nonneg _)
    have hm := hs.mul_left (B*w^4)
    exact (hm.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hb).tsum_le_tsum hb hm

/-- An actual orbit of one test under torus translations, with the Haar
probability law on the displacement. -/
def Translates.ofFourier (f : UnitTorusL2) {w C B : ℝ} (hw : 0 < w)
    (hC : ‖f‖^2 ≤ C) (hB : 0 ≤ B)
    (hf : ∀ k, ‖(torusOperatorFourierBasis 1).repr f k‖^2 ≤ B*w^4) : Translates where
  P := haar
  f z := torusTranslationIsometry z f
  w := w
  wpos := hw
  C := C
  nonneg := (sq_nonneg _).trans hC
  B := B
  Bpos := hB
  size z := by rw [LinearIsometryEquiv.norm_map]; exact hC
  frame u hu := by
    have h := translate_frame f hf u
    rw [hu,one_pow,mul_one] at h
    exact h

end Critical.ShortTest
