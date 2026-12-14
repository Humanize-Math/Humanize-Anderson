import FixedMass.PhysicalMeanCovariance
import FixedMass.MarkedCumulantFlow

/-! The exact constant-mode equation for the physical marked kernel. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ENNReal FixedMass InnerProductSpace
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem physicalMarkedMean_hasDerivAt_covariance {Ω : Type*} [MeasurableSpace Ω]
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
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J (t : ℝ) p := effectiveMarked (cutoffGreenLog m hm r₀ t) (U.operator p)
    let e := torusOperatorFourierBasis 1
    let a := ∫ p, kernelPair (V p) (e 0) (e 0) ∂μ
    let j (t : ℝ) := ∫ p, kernelPair (J t p) (e 0) (e 0) ∂μ
    let cov (A B : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) (k : Grid 4) :=
      (∫ p, kernelPair (A p) (e 0) (e k) * kernelPair (B p) (e k) (e 0) ∂μ) -
        (∫ p, kernelPair (A p) (e 0) (e k) ∂μ) * (∫ p, kernelPair (B p) (e k) (e 0) ∂μ)
    let σ := heatConnectorMeasure m (cutoffTime r₀ s)
    let d := (heatConnectorWeight m (cutoffTime r₀ s) 0 : ℂ)
    HasDerivAt j (2 * d * (a * j s) + (∫ k, cov V (J s) k ∂σ) + (∫ k, cov (J s) V k ∂σ)) s := by
  intro μ U V J e a j cov σ d
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let H := cutoffHeatLog m hr s
  let τ (t : ℝ) := cutoffTime r₀ t
  let sMax := s + δ
  let D := 1 + (U.bound + U.bound ^ 2 * c⁻¹) + (1 + U.bound * c⁻¹) ^ 2 + 2 * τ sMax
  have hD₁ : 1 ≤ D := by
    dsimp only [D]
    have ht := cutoffTime_pos hr sMax
    nlinarith only [U.bound_nonneg, mul_nonneg (sq_nonneg U.bound) (inv_nonneg.mpr hc.le),
      sq_nonneg (1 + U.bound * c⁻¹),ht]
  have hD := zero_le_one.trans hD₁
  have hUnit (t : ℝ) (ht : t ∈ Metric.ball s δ) (p) : IsUnit (1 - U.operator p * cutoffGreenLog m hm r₀ t) := by
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr t)]
    exact screenedFactor_isUnit_of_positive_gap hm (cutoffTime_pos hr t) hc _ (U.operator_inner_symmetric p) (hGap t ht p)
  have hFields (t : ℝ) (ht : t ∈ Metric.ball s δ) (p) :
      ‖ordinaryEffectivePath hm r₀ U.operator t p‖ ≤ D ∧ ‖J t p‖ ≤ D := by
    have h := effective_fields_norm_le hm (cutoffTime_pos hr t) hc (U.operator p) (U.operator_inner_symmetric p) (hGap t ht p)
    simp only [ordinaryEffectivePath,J,cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr t)]
    have hOp := U.operator_norm_le p
    have hBound := U.bound_nonneg
    have hτ := cutoffTime_pos hr sMax
    constructor
    · refine h.1.trans ((add_le_add hOp (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hOp 2) (inv_nonneg.mpr hc.le))).trans ?_)
      dsimp only [D]
      nlinarith only [hτ,sq_nonneg (1 + U.bound * c⁻¹)]
    · refine h.2.trans ((pow_le_pow_left₀ (by positivity)
        (add_le_add_left (mul_le_mul_of_nonneg_right hOp (inv_nonneg.mpr hc.le)) 1) 2).trans ?_)
      dsimp only [D]
      nlinarith only [hτ,hBound,mul_nonneg (sq_nonneg U.bound) (inv_nonneg.mpr hc.le)]
  have hHeat (t : ℝ) (ht : t ∈ Metric.ball s δ) : ‖cutoffHeatLog m hr t‖ ≤ D := by
    have hτ := cutoffTime_pos hr t
    have hF : freeHeatSymbol (τ t) m ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hm.le)
    have hTime : τ t ≤ τ sMax := by
      have h := Metric.mem_ball.mp ht
      rw [Real.dist_eq] at h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [sMax]; linarith only [(abs_lt.mp h).2])) (sq_nonneg _)
    refine (norm_smul_le (2 * cutoffTime r₀ t) (massiveHeat m (cutoffTime r₀ t) hτ)).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((massiveHeat_norm_le hτ).trans hF) (by positivity)).trans ?_
    rw [mul_one]
    refine (mul_le_mul_of_nonneg_left hTime (by norm_num)).trans ?_
    dsimp only [D]
    nlinarith only [U.bound_nonneg,mul_nonneg (sq_nonneg U.bound) (inv_nonneg.mpr hc.le),sq_nonneg (1 + U.bound * c⁻¹)]
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hV := measurable_ordinaryEffectivePath_apply hm hr U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable (hUnit s hs)
  have hJ (u : UnitTorusL2) : Measurable (fun p ↦ J s p u) := by
    have hK := cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
    have h := hUnit s hs
    simp only [cutoffGreenLog,hK] at h
    simpa only [J,cutoffGreenLog,hK] using measurable_effectiveMarked_apply U.operator U.bound_nonneg
      U.operator_norm_le U.operator_measurable hm (cutoffTime_pos hr s) h u
  have hVb (p) : ‖V p‖ ≤ D := (hFields s hs p).1
  have hJb (p) : ‖J s p‖ ≤ D := (hFields s hs p).2
  have hOff (k l : Grid 4) (hkl : l ≠ k) : (∫ p, kernelPair (V p) (e k) (e l) ∂μ) = 0 := by
    simpa only [V,ordinaryEffectivePath,cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)] using
      physicalEffectivePotential_offDiagonal_mean_zero φ W m (cutoffTime r₀ s) hm (cutoffTime_pos hr s)
        hB hε strength C L q k l hkl
  have hVJ := mean_cutoffHeat_eq_product_add_covariance μ (m := m) (s := s) hr hD₁ V (J s) hV hJ hVb hJb
    (fun k hk ↦ Or.inl (hOff 0 k hk))
  have hJV := mean_cutoffHeat_eq_product_add_covariance μ (m := m) (s := s) hr hD₁ (J s) V hJ hV hJb hVb
    (fun k hk ↦ Or.inr (hOff k 0 hk.symm))
  change (∫ p, kernelPair (V p * H * J s p) (e 0) (e 0) ∂μ) = d * (a * j s) + ∫ k, cov V (J s) k ∂σ at hVJ
  change (∫ p, kernelPair (J s p * H * V p) (e 0) (e 0) ∂μ) = d * (j s * a) + ∫ k, cov (J s) V k ∂σ at hJV
  have hDeriv := marked_tested_cumulant_derivative (I := Fin 1) (p := μ) hm hr hδ U.bound_nonneg hD
    U.operator U.operator_norm_le U.operator_measurable hUnit (fun t ht p ↦ (hFields t ht p).1)
    (fun t ht p ↦ (hFields t ht p).2) hHeat 0 (fun _ ↦ e 0) (fun _ ↦ e 0)
  dsimp only at hDeriv
  simp only [Fin.sum_univ_one,Function.update_self,uvOrderedCumulant_fin_one,if_true] at hDeriv
  change HasDerivAt j (∫ p, kernelPair (J s p * H * V p + V p * H * J s p) (e 0) (e 0) ∂μ) s at hDeriv
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hInt (F G : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator)
      (hF : ∀ u, Measurable (fun p ↦ F p u)) (hG : ∀ u, Measurable (fun p ↦ G p u))
      (hFb : ∀ p, ‖F p‖ ≤ D) (hGb : ∀ p, ‖G p‖ ≤ D) :
      Integrable (fun p ↦ kernelPair (F p * H * G p) (e 0) (e 0)) μ := by
    have hM (u : UnitTorusL2) : Measurable (fun p ↦ (F p * H * G p) u) :=
      measurable_operator_apply_random F hF (H.measurable.comp (hG u))
    refine (integrable_const (D * ‖H‖ * D)).mono' (measurable_kernelPair hM (e 0) (e 0)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have h := kernelPair_norm_le (F p * H * G p) (e 0) (e 0)
    rw [e.orthonormal.norm_eq_one 0,one_mul,mul_one] at h
    exact h.trans ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hFb p) (norm_nonneg _)))
      (hGb p) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))))
  apply hDeriv.congr_deriv
  simp only [kernelPair,ContinuousLinearMap.add_apply,inner_add_right]
  change (∫ p, kernelPair (J s p * H * V p) (e 0) (e 0) + kernelPair (V p * H * J s p) (e 0) (e 0) ∂μ) = _
  rw [integral_add (hInt _ _ hJ hV hJb hVb) (hInt _ _ hV hJ hVb hJb),hVJ,hJV]
  ring

end FixedMass
