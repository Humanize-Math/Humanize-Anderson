import FixedMass.PhysicalMeanPath
import FixedMass.EffectiveFourierSymmetry
import FixedMass.MarkedKernelForm

/-! The exact mean-square and covariance decomposition in v9, §4.2. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem mean_cutoffHeat_eq_product_add_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ s M : ℝ} (hr : 0 < r₀) (hM : 1 ≤ M)
    (V W : Ω → UnitTorusOperator) (hV : ∀ u, Measurable (fun ω ↦ V ω u))
    (hW : ∀ u, Measurable (fun ω ↦ W ω u)) (hBoundV : ∀ ω, ‖V ω‖ ≤ M) (hBoundW : ∀ ω, ‖W ω‖ ≤ M)
    (hOff : let e := torusOperatorFourierBasis 1; ∀ k ≠ 0,
      (∫ ω, kernelPair (V ω) (e 0) (e k) ∂P) = 0 ∨ (∫ ω, kernelPair (W ω) (e k) (e 0) ∂P) = 0) :
    let e := torusOperatorFourierBasis 1
    let τ := cutoffTime r₀ s
    let H := cutoffHeatLog m hr s
    let X (k : Grid 4) (ω : Ω) := kernelPair (V ω) (e 0) (e k)
    let Y (k : Grid 4) (ω : Ω) := kernelPair (W ω) (e k) (e 0)
    let a := ∫ ω, X 0 ω ∂P
    let b := ∫ ω, Y 0 ω ∂P
    let C (k : Grid 4) := (∫ ω, X k ω * Y k ω ∂P) - (∫ ω, X k ω ∂P) * (∫ ω, Y k ω ∂P)
    (∫ ω, kernelPair (V ω * H * W ω) (e 0) (e 0) ∂P) =
      (heatConnectorWeight m τ 0 : ℂ) * (a * b) + ∫ k, C k ∂heatConnectorMeasure m τ := by
  intro e τ H X Y a b C
  let μ := heatConnectorMeasure m τ
  let D (k : Grid 4) := (∫ ω, X k ω ∂P) * (∫ ω, Y k ω ∂P)
  let F (k : Grid 4) := ∫ ω, X k ω * Y k ω ∂P
  letI : Fact (0 < τ) := ⟨cutoffTime_pos hr s⟩
  have hPair (A : UnitTorusOperator) (hA : ‖A‖ ≤ M) (k l : Grid 4) : ‖kernelPair A (e k) (e l)‖ ≤ M := by
    have h := kernelPair_norm_le A (e k) (e l)
    rw [e.orthonormal.norm_eq_one k, e.orthonormal.norm_eq_one l, one_mul, mul_one] at h
    exact h.trans hA
  have hXb (k : Grid 4) (ω : Ω) : ‖X k ω‖ ≤ M := hPair (V ω) (hBoundV ω) 0 k
  have hYb (k : Grid 4) (ω : Ω) : ‖Y k ω‖ ≤ M := hPair (W ω) (hBoundW ω) k 0
  have hXi (k : Grid 4) : Integrable (X k) P := (integrable_const M).mono'
    (measurable_kernelPair hV (e 0) (e k)).aestronglyMeasurable (Eventually.of_forall (hXb k))
  have hYi (k : Grid 4) : Integrable (Y k) P := (integrable_const M).mono'
    (measurable_kernelPair hW (e k) (e 0)).aestronglyMeasurable (Eventually.of_forall (hYb k))
  have hProd (k : Grid 4) (ω : Ω) : ‖X k ω * Y k ω‖ ≤ M ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (hXb k ω) (hYb k ω) (norm_nonneg _) (zero_le_one.trans hM)
  have hFi (k : Grid 4) : Integrable (fun ω ↦ X k ω * Y k ω) P := (integrable_const (M ^ 2)).mono'
    ((measurable_kernelPair hV (e 0) (e k)).mul (measurable_kernelPair hW (e k) (e 0))).aestronglyMeasurable
    (Eventually.of_forall (hProd k))
  have hF : Integrable F μ := by
    refine (integrable_const (M ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun k ↦ ?_)
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (hFi k).norm (integrable_const _) (hProd k)).trans_eq (by simp))
  have hD : Integrable D μ := by
    have hMean {Z : Ω → ℂ} (hZ : Integrable Z P) (hZb : ∀ ω, ‖Z ω‖ ≤ M) : ‖∫ ω, Z ω ∂P‖ ≤ M :=
      (norm_integral_le_integral_norm _).trans ((integral_mono hZ.norm (integrable_const _) hZb).trans_eq (by simp))
    refine (integrable_const (M ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun k ↦ ?_)
    dsimp only [D]
    rw [norm_mul, pow_two]
    exact mul_le_mul (hMean (hXi k) (hXb k)) (hMean (hYi k) (hYb k)) (norm_nonneg _) (zero_le_one.trans hM)
  have hSource := testedCumulant_heat_connector (I := Fin 1) (p := P) hr (m := m) (s := s)
    hM (fun _ _ ↦ 0) 0 V W (e 0) (e 0) (fun _ ↦ measurable_const)
    (fun _ _ ↦ by simpa using zero_le_one.trans hM) hV hW hBoundV hBoundW
  have hS : (∫ ω, kernelPair (V ω * H * W ω) (e 0) (e 0) ∂P) = ∫ k, F k ∂μ := by
    simpa only [uvOrderedCumulant_fin_one, Function.update_self] using hSource
  have hMean : (∫ k, D k ∂μ) = (heatConnectorWeight m τ 0 : ℂ) * (a * b) := by
    rw [heatConnectorMeasure_integral (cutoffTime_pos hr s) hD, tsum_eq_single 0]
    · change heatConnectorWeight m τ 0 • (a * b) = _
      rw [Complex.real_smul]
    · intro k hk
      change heatConnectorWeight m τ k • ((∫ ω, X k ω ∂P) * (∫ ω, Y k ω ∂P)) = 0
      rcases hOff k hk with h | h
      · rw [h,zero_mul,smul_zero]
      · rw [h,mul_zero,smul_zero]
  rw [hS, ← hMean, show (∫ k, C k ∂μ) = (∫ k, F k ∂μ) - (∫ k, D k ∂μ) from integral_sub hF hD]
  ring

theorem mean_cutoffHeat_eq_square_add_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ s M : ℝ} (hr : 0 < r₀) (hM : 1 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ u, Measurable (fun ω ↦ V ω u)) (hBound : ∀ ω, ‖V ω‖ ≤ M)
    (hOff : let e := torusOperatorFourierBasis 1; ∀ k ≠ 0, (∫ ω, kernelPair (V ω) (e 0) (e k) ∂P) = 0) :
    let e := torusOperatorFourierBasis 1
    let τ := cutoffTime r₀ s
    let H := cutoffHeatLog m hr s
    let X (k : Grid 4) (ω : Ω) := kernelPair (V ω) (e 0) (e k)
    let Y (k : Grid 4) (ω : Ω) := kernelPair (V ω) (e k) (e 0)
    let a := ∫ ω, X 0 ω ∂P
    let C (k : Grid 4) := (∫ ω, X k ω * Y k ω ∂P) - (∫ ω, X k ω ∂P) * (∫ ω, Y k ω ∂P)
    (∫ ω, kernelPair (V ω * H * V ω) (e 0) (e 0) ∂P) =
      (heatConnectorWeight m τ 0 : ℂ) * a ^ 2 + ∫ k, C k ∂heatConnectorMeasure m τ := by
  simpa only [pow_two] using mean_cutoffHeat_eq_product_add_covariance (m := m) (s := s)
    P hr hM V V hV hV hBound hBound (fun k hk ↦ Or.inl (hOff k hk))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 650000 in
theorem physicalEffectivePotential_offDiagonal_mean_zero (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (k l : Grid 4) (hkl : l ≠ k) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ (φ.measurable_sample W ε)) q
    let V (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
    let e := torusOperatorFourierBasis 1
    (∫ p, kernelPair (V p) (e k) (e l) ∂μ) = 0 := by
  intro ξ μ U V e
  obtain ⟨x,hx⟩ := exists_unitTorus_character_ne_one (sub_ne_zero.mpr hkl)
  let F (p : Ω × (Fin n → UnitTorusCandidate)) (_ : Unit) := effectiveFourierEntries m τ hm hτ (U.operator p) k l
  let α := compactTorusCharacter 1 (l - k) x
  let G (p : Ω × (Fin n → UnitTorusCandidate)) (_ : Unit) := α • effectiveFourierEntries m τ hm hτ (U.operator p) k l
  have hLaw : μ.map G = μ.map F := by
    simpa only [neg_neg] using law_physicalEffectiveFourier_translate φ W m τ hm hτ hB hε strength C L q (-x)
      (fun _ : Unit ↦ k) (fun _ : Unit ↦ l)
  have hmE : Measurable (fun p ↦ effectiveFourierEntries m τ hm hτ (U.operator p) k l) := by
    have h : Measurable (fun p ↦ effectiveAction m τ hm hτ (U.operator p) (e l)) :=
      U.measurable_effectiveAction m τ hm hτ (e l)
    have hRead : Measurable (fun z : UnitTorusL2 ↦ ⟪e k, z⟫_ℂ) := (innerSL ℂ (e k)).measurable
    have h' := (hRead.comp (measurable_fst.comp h)).prodMk
      ((hRead.comp (measurable_fst.comp (measurable_snd.comp h))).prodMk
        (hRead.comp (measurable_snd.comp (measurable_snd.comp h))))
    simpa only [effectiveFourierEntries, effectiveAction, torusOperatorKernelCoeff, e,
      torusOperatorFourierBasis_apply, Function.comp_apply] using h'
  have hF : Measurable F := measurable_pi_lambda _ fun _ ↦ hmE
  have hG : Measurable G := measurable_pi_lambda _ fun _ ↦ measurable_const.smul hmE
  let J (z : Unit → ℂ × ℂ × ℂ) : ℂ := (z ()).1
  have hJ : Measurable J := measurable_fst.comp (measurable_pi_apply ())
  have hInt : (∫ p, J (G p) ∂μ) = ∫ p, J (F p) ∂μ := by
    rw [← integral_map hG.aemeasurable hJ.aestronglyMeasurable, hLaw,
      integral_map hF.aemeasurable hJ.aestronglyMeasurable]
  simp only [J, G, F, effectiveFourierEntries, Prod.smul_mk, smul_eq_mul, torusOperatorKernelCoeff] at hInt
  rw [integral_const_mul] at hInt
  change α * (∫ p, ⟪torusOperatorMode 1 k, V p (torusOperatorMode 1 l)⟫_ℂ ∂μ) =
    ∫ p, ⟪torusOperatorMode 1 k, V p (torusOperatorMode 1 l)⟫_ℂ ∂μ at hInt
  have h := sub_mul α 1 (∫ p, ⟪torusOperatorMode 1 k, V p (torusOperatorMode 1 l)⟫_ℂ ∂μ)
  rw [hInt, one_mul, sub_self] at h
  simpa only [e, torusOperatorFourierBasis_apply, kernelPair] using
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hx)

set_option maxHeartbeats 1300000 in
theorem physicalNormalizedMean_hasDerivAt_covariance (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength C : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) {s δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hGap : ∀ t ∈ Metric.ball s δ, ∀ p (u : UnitTorusDomain),
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (cutoffTime r₀ t) hm (cutoffTime_pos hr t)
          ((physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C (φ.sample W ε)
            (φ.measurable_sample W ε)) q).operator p) u⟫_ℂ).re) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ (φ.measurable_sample W ε)) q
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let e := torusOperatorFourierBasis 1
    let X (k : Grid 4) p := kernelPair (V p) (e 0) (e k)
    let Y (k : Grid 4) p := kernelPair (V p) (e k) (e 0)
    let cov (k : Grid 4) := (∫ p, X k p * Y k p ∂μ) - (∫ p, X k p ∂μ) * (∫ p, Y k p ∂μ)
    let a (t : ℝ) := physicalNormalizedMean P L m hm r₀ hB strength ε ξ (φ.measurable_sample W ε) q (e 0) (C,t)
    let τ := cutoffTime r₀ s
    HasDerivAt a (2 * a s + 2 * freeHeatSymbol τ m * (a s)^2 +
      τ * (∫ k, cov k ∂heatConnectorMeasure m τ).re) s := by
  intro ξ μ U V e X Y cov a τ
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let hτ : 0 < τ := cutoffTime_pos hr s
  let K := cutoffGreen m τ hm hτ
  have hVeq (p) : V p = effectivePotential K (U.operator p) := by
    unfold V ordinaryEffectivePath K
    rw [cutoffGreenLog, cutoffGreenPath_of_pos hm hτ]
  have hInv (p) : IsUnit (1 - U.operator p * K) := screenedFactor_isUnit_of_positive_gap hm hτ hc _
    (U.operator_inner_symmetric p) (hGap s (Metric.mem_ball_self hδ) p)
  have hV (z : UnitTorusL2) : Measurable (fun p ↦ V p z) := by
    simp only [hVeq]
    exact measurable_effectivePotential_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      hm hτ hInv z
  let M := 1 + U.bound + U.bound ^ 2 * c⁻¹
  have hM : 1 ≤ M := by
    dsimp only [M]
    exact le_add_of_nonneg_right (by positivity : 0 ≤ U.bound ^ 2 * c⁻¹) |>.trans'
      (le_add_of_nonneg_right U.bound_nonneg)
  have hBound (p) : ‖V p‖ ≤ M := by
    rw [hVeq]
    exact ((effective_fields_norm_le hm hτ hc (U.operator p) (U.operator_inner_symmetric p)
      (hGap s (Metric.mem_ball_self hδ) p)).1.trans (add_le_add (U.operator_norm_le p)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le p) 2)
          (inv_nonneg.mpr hc.le)))).trans (by dsimp only [M]; linarith)
  have hOff (k : Grid 4) (hk : k ≠ 0) : (∫ p, X k p ∂μ) = 0 := by
    simp only [X, hVeq]
    exact physicalEffectivePotential_offDiagonal_mean_zero φ W m τ hm hτ hB hε strength C L q 0 k hk
  have hSplit := mean_cutoffHeat_eq_square_add_covariance μ (m := m) (s := s) hr hM V hV hBound hOff
  let b := ∫ p, X 0 p ∂μ
  let J (p) := kernelPair (V p * cutoffHeatLog m hr s * V p) (e 0) (e 0)
  change (∫ p, J p ∂μ) = (heatConnectorWeight m τ 0 : ℂ) * b^2 + ∫ k, cov k ∂heatConnectorMeasure m τ at hSplit
  have hX : Integrable (X 0) μ := (integrable_const M).mono'
    (measurable_kernelPair hV (e 0) (e 0)).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      have h := kernelPair_norm_le (V p) (e 0) (e 0)
      rw [e.orthonormal.norm_eq_one 0, one_mul, mul_one] at h
      exact h.trans (hBound p))
  have hJ : Integrable J μ := by
    let H := cutoffHeatLog m hr s
    have hMeas (u : UnitTorusL2) : Measurable (fun p ↦ (V p * H * V p) u) :=
      measurable_operator_apply_random V hV (H.measurable.comp (hV u))
    refine (integrable_const (M * ‖H‖ * M)).mono' (measurable_kernelPair hMeas (e 0) (e 0)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have h := kernelPair_norm_le (V p * H * V p) (e 0) (e 0)
    rw [e.orthonormal.norm_eq_one 0, one_mul, mul_one] at h
    exact h.trans ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hBound p) (norm_nonneg _)))
      (hBound p) (norm_nonneg _) (mul_nonneg (zero_le_one.trans hM) (norm_nonneg _))))
  have hXi (p) : (X 0 p).im = 0 := by
    have h := effectivePotential_inner_symmetric hm hτ (hInv p) (U.operator_inner_symmetric p) (e 0) (e 0)
    rw [← hVeq] at h
    have hz : starRingEnd ℂ (X 0 p) = X 0 p := (inner_conj_symm _ _).trans h
    have hi := congrArg Complex.im hz
    rw [Complex.conj_im] at hi
    linarith
  have hb : b.im = 0 := by
    change (∫ p, X 0 p ∂μ).im = 0
    rw [← show (∫ p, (X 0 p).im ∂μ) = (∫ p, X 0 p ∂μ).im from Complex.imCLM.integral_comp_comm hX]
    simp only [hXi, integral_zero]
  have ha : a s = τ * b.re := by
    change (∫ p, τ * (X 0 p).re ∂μ) = _
    rw [integral_const_mul]
    exact congrArg (τ * ·) (Complex.reCLM.integral_comp_comm hX)
  have hHeat : heatConnectorWeight m τ 0 = 2 * τ * freeHeatSymbol τ m := by
    simp [heatConnectorWeight, massiveFrequency, periodicFrequency, squareSum]
  have hReal := congrArg Complex.re hSplit
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two,
    Complex.mul_re, hb, zero_mul, sub_zero, hHeat] at hReal
  have hDeriv := physicalNormalizedMean_hasDerivAt_logScale (P := P) L m hm hr hB strength ε ξ
    (φ.measurable_sample W ε) q (e 0) C hδ hc hGap
  change HasDerivAt a (2 * a s + τ * ∫ p, (J p).re ∂μ) s at hDeriv
  have hDerivEq : 2 * a s + τ * (∫ p, (J p).re ∂μ) =
      2 * a s + 2 * freeHeatSymbol τ m * (a s)^2 + τ * (∫ k, cov k ∂heatConnectorMeasure m τ).re := by
    rw [show (∫ p, (J p).re ∂μ) = (∫ p, J p ∂μ).re from Complex.reCLM.integral_comp_comm hJ,
      hReal, ha]
    ring
  rwa [hDerivEq] at hDeriv

end FixedMass
