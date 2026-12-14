import FixedMass.PhysicalMeanCovariance
import PAM4D.UVBinaryCumulant
import PAM4D.TaggedRootedCovariance

/-! The exact zero-mode covariance flow between screening changes. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators Classical ENNReal FixedMass InnerProductSpace
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalTestedCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℂ) : ℂ :=
  (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P)

def physicalTestedConnectedThird {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Z : Ω → ℂ) : ℂ :=
  physicalTestedCovariance P X (Y * Z) - (∫ ω, Y ω ∂P) * physicalTestedCovariance P X Z -
    (∫ ω, Z ω ∂P) * physicalTestedCovariance P X Y

set_option maxHeartbeats 1000000 in
theorem physicalTestedConnectedThird_eq_ordered {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y Z : Ω → ℂ) (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) {D : ℝ} (hD : 1 ≤ D)
    (hXb : ∀ ω, ‖X ω‖ ≤ D) (hYb : ∀ ω, ‖Y ω‖ ≤ D) (hZb : ∀ ω, ‖Z ω‖ ≤ D) :
    physicalTestedConnectedThird P X Y Z = uvOrderedCumulant P ![Y,Z,X] := by
  letI : DecidableEq (Fin 2) := fun i j ↦ Classical.propDecidable (i = j)
  let E := momentEnvelopeAlgebra (fun _ : Ω ↦ D) (constantEnvelope hD)
  let hPow (n : ℕ) : Integrable (fun _ : Ω ↦ D^n) P := integrable_const _
  let x : E := boundedSample hD X hX hXb
  let y : E := boundedSample hD Y hY hYb
  let z : E := boundedSample hD Z hZ hZb
  let A (_ : Fin 2) := x
  have h := finiteCumulant_updated_mul (momentEnvelopeExpectation (hB := constantEnvelope hD) hPow)
    (momentEnvelopeExpectation_one hPow) A 0 y z
  rw [momentEnvelopeExpectation_cumulant hPow, momentEnvelopeConnectorSource_eq_wilsonDensities hPow A 0 y z 1
    (fun _ ↦ X) Y Z (fun _ ↦ rfl) (by ext ω; simp [y,boundedSample]) rfl,one_mul] at h
  have hI : hierarchyRemaining (0 : Fin 2) = {1} := by
    ext i
    fin_cases i <;> simp [hierarchyRemaining]
  have hPower : ({1} : Finset (Fin 2)).powerset = {∅,{1}} := by
    ext i
    simp [Finset.subset_singleton_iff]
  have hCov (G : Ω → ℂ) : uvOrderedCumulant P ![G,X] = physicalTestedCovariance P X G := by
    simp [uvOrderedCumulant_two,physicalTestedCovariance,mul_comm]
  have hLeft : uvOrderedCumulant P (fun i ω ↦ (update A 0 (y*z) i).1 ω) = physicalTestedCovariance P X (Y*Z) := by
    rw [← hCov (Y*Z)]
    congr 1
    funext i ω
    fin_cases i <;> simp [A,x,y,z,boundedSample]
  rw [hLeft,hI,wilsonTwoRootDensity_singleton_eq_third,hPower] at h
  have hEmpty : (∅ : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
    rw [Finset.mem_singleton]
    exact (Finset.singleton_ne_empty 1).symm
  simp only [Finset.sum_insert hEmpty,
    Finset.sum_singleton,Finset.sdiff_empty,Finset.sdiff_self,wilsonOneRootDensity_empty_eq_mean,
    wilsonOneRootDensity_singleton_eq_covariance,hCov] at h
  rw [physicalTestedConnectedThird,h]
  ring

private theorem norm_physicalTestedCovariance_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℂ} {A B : ℝ} (hA : 0 ≤ A)
    (hX : ∀ ω, ‖X ω‖ ≤ A) (hY : ∀ ω, ‖Y ω‖ ≤ B) : ‖physicalTestedCovariance P X Y‖ ≤ 2*A*B := by
  have hIX : ‖∫ ω, X ω ∂P‖ ≤ A := by
    simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hX)
  have hIY : ‖∫ ω, Y ω ∂P‖ ≤ B := by
    simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hY)
  have hProd (ω : Ω) : ‖X ω * Y ω‖ ≤ A*B := by
    rw [norm_mul]
    exact mul_le_mul (hX ω) (hY ω) (norm_nonneg _) hA
  have hI : ‖∫ ω, X ω * Y ω ∂P‖ ≤ A*B := by
    simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hProd)
  unfold physicalTestedCovariance
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add hI (mul_le_mul hIX hIY (norm_nonneg _) hA)).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
theorem ordinary_tested_variance_hasDerivAt_zeroMode {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ g, Measurable (fun ω ↦ U ω g))
    (hUnit : ∀ t ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ t))
    (hV : ∀ t ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U t ω‖ ≤ D)
    (hH : ∀ t ∈ Metric.ball s δ, ‖cutoffHeatLog m hr t‖ ≤ D)
    (hOff : let e := torusOperatorFourierBasis 1; let V := ordinaryEffectivePath hm r₀ U s;
      ∀ k ≠ 0, (∫ ω, kernelPair (V ω) (e 0) (e k) ∂P) = 0 ∧
        (∫ ω, kernelPair (V ω) (e k) (e 0) ∂P) = 0) :
    let e := torusOperatorFourierBasis 1
    let V := ordinaryEffectivePath hm r₀ U
    let X (t : ℝ) (ω : Ω) := kernelPair (V t ω) (e 0) (e 0)
    let Y (k : Grid 4) (ω : Ω) := kernelPair (V s ω) (e 0) (e k)
    let Z (k : Grid 4) (ω : Ω) := kernelPair (V s ω) (e k) (e 0)
    let a := ∫ ω, X s ω ∂P
    let b (t : ℝ) := physicalTestedCovariance P (X t) (X t)
    let τ := cutoffTime r₀ s
    HasDerivAt b (4 * (heatConnectorWeight m τ 0 : ℂ) * (a * b s) +
      2 * ∫ k, physicalTestedConnectedThird P (X s) (Y k) (Z k) ∂heatConnectorMeasure m τ) s := by
  classical
  letI : DecidableEq (Fin 2) := fun i j ↦ Classical.propDecidable (i = j)
  intro e V X Y Z a b τ
  let σ := heatConnectorMeasure m τ
  letI : Fact (0 < τ) := ⟨cutoffTime_pos hr s⟩
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hPair (k l : Grid 4) (ω : Ω) : ‖kernelPair (V s ω) (e k) (e l)‖ ≤ D := by
    have h := kernelPair_norm_le (V s ω) (e k) (e l)
    rw [e.orthonormal.norm_eq_one k,e.orthonormal.norm_eq_one l,one_mul,mul_one] at h
    exact h.trans (hV s hs ω)
  let F (k : Grid 4) := physicalTestedCovariance P (X s) (Y k * Z k)
  let A (k : Grid 4) := (∫ ω, Y k ω ∂P) * physicalTestedCovariance P (X s) (Z k)
  let B (k : Grid 4) := (∫ ω, Z k ω ∂P) * physicalTestedCovariance P (X s) (Y k)
  have hFi : Integrable F σ := by
    refine (integrable_const (2*D*(D*D))).mono' Measurable.of_discrete.aestronglyMeasurable (.of_forall fun k ↦ ?_)
    exact norm_physicalTestedCovariance_le P hD (hPair 0 0) (fun ω ↦ by
      change ‖Y k ω * Z k ω‖ ≤ D*D
      rw [norm_mul]
      exact mul_le_mul (hPair 0 k ω) (hPair k 0 ω) (norm_nonneg _) hD)
  have hSingle (G H : Grid 4 → Ω → ℂ) (hG : ∀ k ω, ‖G k ω‖ ≤ D) (hH : ∀ k ω, ‖H k ω‖ ≤ D) :
      Integrable (fun k ↦ (∫ ω, G k ω ∂P) * physicalTestedCovariance P (X s) (H k)) σ := by
    refine (integrable_const (D*(2*D*D))).mono' Measurable.of_discrete.aestronglyMeasurable (.of_forall fun k ↦ ?_)
    rw [norm_mul]
    have hGb : ‖∫ ω, G k ω ∂P‖ ≤ D := by
      simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ := P) (.of_forall (hG k))
    exact mul_le_mul hGb
      (norm_physicalTestedCovariance_le P hD (hPair 0 0) (hH k)) (norm_nonneg _) hD
  have hAi : Integrable A σ := hSingle Y Z (hPair 0) (fun k ↦ hPair k 0)
  have hBi : Integrable B σ := hSingle Z Y (fun k ↦ hPair k 0) (hPair 0)
  have hMA : (∫ k, A k ∂σ) = (heatConnectorWeight m τ 0 : ℂ) * (a*b s) := by
    rw [heatConnectorMeasure_integral (cutoffTime_pos hr s) hAi,tsum_eq_single 0]
    · change heatConnectorWeight m τ 0 • (a * b s) = _
      rw [Complex.real_smul]
    · intro k hk
      change heatConnectorWeight m τ k • ((∫ ω, Y k ω ∂P) * physicalTestedCovariance P (X s) (Z k)) = 0
      rw [(hOff k hk).1,zero_mul,smul_zero]
  have hMB : (∫ k, B k ∂σ) = (heatConnectorWeight m τ 0 : ℂ) * (a*b s) := by
    rw [heatConnectorMeasure_integral (cutoffTime_pos hr s) hBi,tsum_eq_single 0]
    · change heatConnectorWeight m τ 0 • (a * b s) = _
      rw [Complex.real_smul]
    · intro k hk
      change heatConnectorWeight m τ k • ((∫ ω, Z k ω ∂P) * physicalTestedCovariance P (X s) (Y k)) = 0
      rw [(hOff k hk).2,zero_mul,smul_zero]
  have hDeriv := ordinary_tested_cumulant_heat_derivative (I := Fin 2) (p := P) hm hr hδ hM hD U hU hApply
    hUnit hV hH (fun _ ↦ e 0) (fun _ ↦ e 0)
  dsimp only at hDeriv
  simp only [uvOrderedCumulant_two] at hDeriv
  change HasDerivAt b _ s at hDeriv
  apply hDeriv.congr_deriv
  have hUpd (i : Fin 2) (k : Grid 4) :
      (∫ ω, update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 0 ω *
          update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 1 ω ∂P) -
        (∫ ω, update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 0 ω ∂P) *
          (∫ ω, update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 1 ω ∂P) = F k := by
    fin_cases i <;> simp [F,physicalTestedCovariance,Function.update,mul_comm]
  change (∑ i : Fin 2, ∫ k, (∫ ω, update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 0 ω *
        update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 1 ω ∂P) -
      (∫ ω, update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 0 ω ∂P) *
        (∫ ω, update (fun _ : Fin 2 ↦ X s) i (Y k * Z k) 1 ω ∂P) ∂σ) = _
  simp_rw [hUpd]
  rw [Fin.sum_univ_two]
  have hInt : (∫ k, (F - A - B) k ∂σ) =
      (∫ k, F k ∂σ) - (∫ k, A k ∂σ) - (∫ k, B k ∂σ) :=
    (integral_sub (hFi.sub hAi) hBi).trans (congrArg (· - (∫ k, B k ∂σ)) (integral_sub hFi hAi))
  change (∫ k, F k ∂σ) + (∫ k, F k ∂σ) =
    4 * (heatConnectorWeight m τ 0 : ℂ) * (a*b s) + 2 * ∫ k, (F - A - B) k ∂σ
  rw [hInt,hMA,hMB]
  ring

set_option maxHeartbeats 1600000 in
theorem physicalVariance_hasDerivAt_cumulant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength C : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) {s δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hGap : ∀ t ∈ Metric.ball s δ, ∀ p (u : UnitTorusDomain),
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (cutoffTime r₀ t) hm (cutoffTime_pos hr t)
          ((physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C (φ.sample W ε)
            (φ.measurable_sample W ε)) q).operator p) u⟫_ℂ).re) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C (φ.sample W ε)
      (φ.measurable_sample W ε)) q
    let e := torusOperatorFourierBasis 1
    let V := ordinaryEffectivePath hm r₀ U.operator
    let X (t : ℝ) p := kernelPair (V t p) (e 0) (e 0)
    let Y (k : Grid 4) p := kernelPair (V s p) (e 0) (e k)
    let Z (k : Grid 4) p := kernelPair (V s p) (e k) (e 0)
    let τ := cutoffTime r₀ s
    let a := (τ : ℂ) * ∫ p, X s p ∂μ
    let b (t : ℝ) := physicalTestedCovariance μ (X t) (X t)
    HasDerivAt b (8 * (freeHeatSymbol τ m : ℂ) * (a * b s) +
      2 * ∫ k, uvOrderedCumulant μ ![Y k,Z k,X s] ∂heatConnectorMeasure m τ) s := by
  intro μ U e V X Y Z τ a b
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let M := U.bound
  let R := M + M^2 * c⁻¹
  let D := 1 + R + 2 * cutoffTime r₀ (s+δ)
  have hM : 0 ≤ M := U.bound_nonneg
  have hR : 0 ≤ R := add_nonneg hM (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le))
  have hTime := cutoffTime_pos hr (s+δ)
  have hD₁ : 1 ≤ D := by dsimp only [D]; linarith only [hR,hTime]
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hUnit (t : ℝ) (ht : t ∈ Metric.ball s δ) (p) : IsUnit (1 - U.operator p * cutoffGreenLog m hm r₀ t) := by
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr t)]
    exact screenedFactor_isUnit_of_positive_gap hm (cutoffTime_pos hr t) hc _ (U.operator_inner_symmetric p) (hGap t ht p)
  have hV (t : ℝ) (ht : t ∈ Metric.ball s δ) (p) : ‖V t p‖ ≤ D := by
    have h := (effective_fields_norm_le hm (cutoffTime_pos hr t) hc (U.operator p) (U.operator_inner_symmetric p) (hGap t ht p)).1
    change ‖effectivePotential (cutoffGreenLog m hm r₀ t) (U.operator p)‖ ≤ D
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr t)]
    calc
      _ ≤ ‖U.operator p‖ + ‖U.operator p‖^2 * c⁻¹ := h
      _ ≤ R := add_le_add (U.operator_norm_le p) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le p) 2) (inv_nonneg.mpr hc.le))
      _ ≤ _ := by dsimp only [D]; linarith only [hTime]
  have hH (t : ℝ) (ht : t ∈ Metric.ball s δ) : ‖cutoffHeatLog m hr t‖ ≤ D := by
    have hdist := Metric.mem_ball.mp ht
    rw [Real.dist_eq] at hdist
    refine (cutoffHeatLog_norm_le_of_le hm hr (t := s+δ) (by linarith only [(abs_lt.mp hdist).2])).trans ?_
    dsimp only [D]
    linarith only [hR]
  have hOff (k l : Grid 4) (hkl : l ≠ k) : ∫ p, kernelPair (V s p) (e k) (e l) ∂μ = 0 := by
    simpa only [V,ordinaryEffectivePath,cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)] using
      physicalEffectivePotential_offDiagonal_mean_zero φ W m (cutoffTime r₀ s) hm (cutoffTime_pos hr s)
        hB hε strength C L q k l hkl
  have h := ordinary_tested_variance_hasDerivAt_zeroMode μ hm hr hδ hM hD U.operator U.operator_norm_le
    U.operator_measurable hUnit hV hH (fun k hk ↦ ⟨hOff 0 k hk,hOff k 0 hk.symm⟩)
  apply h.congr_deriv
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable (hUnit s hs)
  have hPair (k l : Grid 4) (p) : ‖kernelPair (V s p) (e k) (e l)‖ ≤ D := by
    have h' := kernelPair_norm_le (V s p) (e k) (e l)
    rw [e.orthonormal.norm_eq_one k,e.orthonormal.norm_eq_one l,one_mul,mul_one] at h'
    exact h'.trans (hV s hs p)
  have hThird (k : Grid 4) : physicalTestedConnectedThird μ (X s) (Y k) (Z k) =
      uvOrderedCumulant μ ![Y k,Z k,X s] := physicalTestedConnectedThird_eq_ordered μ _ _ _
    (measurable_kernelPair hVm (e 0) (e 0)) (measurable_kernelPair hVm (e 0) (e k))
    (measurable_kernelPair hVm (e k) (e 0)) hD₁ (hPair 0 0) (hPair 0 k) (hPair k 0)
  change 4 * (heatConnectorWeight m τ 0 : ℂ) * ((∫ p, X s p ∂μ) * b s) +
    2 * ∫ k, physicalTestedConnectedThird μ (X s) (Y k) (Z k) ∂heatConnectorMeasure m τ = _
  have hHeat : heatConnectorWeight m τ 0 = 2 * τ * freeHeatSymbol τ m := by
    simp [heatConnectorWeight,massiveFrequency,periodicFrequency,squareSum]
  simp_rw [hThird]
  rw [hHeat]
  push_cast
  dsimp only [a]
  ring

end FixedMass
