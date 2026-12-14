import FixedMass.PhysicalMarkedHeatCumulantFlow
import FixedMass.PhysicalMixedProductGenerator

/-! The mixed hierarchy at the physical heat scale, with both marked
attachments and each ordinary attachment in spatial coordinates. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalMarkedSplitGeneratorUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem physicalMarkedHeatCumulant_hasDerivAt_split_residual {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ v))
    (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D)
    (mark : I) (x : I × Bool → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let K := physicalResidualConnector m α τ
    let V := ordinaryEffectivePath hm r₀ U s
    let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
    let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht
      (physicalMarkedEffectiveSlots mark hm r₀ U s i ω) (x (i,false),x (i,true))
    let S (i : I) (A B : Ω → UnitTorusOperator) :=
      ∫ z : UnitTorus × UnitTorus, orderedCumulantSplitSource P X i
        (fun ω ↦ K (z.1-z.2)*physicalHeatSmoothedKernel ht (A ω) (x (i,false),z.1))
        (fun ω ↦ physicalHeatSmoothedKernel ht (B ω) (z.2,x (i,true)))
    HasDerivAt (fun v ↦ physicalHeatCumulant P ht (physicalMarkedEffectiveSlots mark hm r₀ U v) x)
      (∑ i, if i = mark then S i J V + S i V J else S i V V) s := by
  intro τ ht K V J X S
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s hs)
  have hJm (u : UnitTorusL2) : Measurable (fun ω ↦ J ω u) := by
    have hK := cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
    have h := hUnit s hs
    simp only [cutoffGreenLog,hK] at h
    simpa only [J,cutoffGreenLog,hK] using measurable_effectiveMarked_apply U hM hU hApply hm
      (cutoffTime_pos hr s) h u
  have hXm (i : I) : Measurable (X i) := by
    by_cases h : i = mark
    · simpa only [X,physicalMarkedEffectiveSlots,if_pos h] using measurable_kernelPair hJm
        (physicalHeatVector ht (x (i,false))) (physicalHeatVector ht (x (i,true)))
    · simpa only [X,physicalMarkedEffectiveSlots,if_neg h] using measurable_kernelPair hVm
        (physicalHeatVector ht (x (i,false))) (physicalHeatVector ht (x (i,true)))
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hXb (i : I) (ω : Ω) : ‖X i ω‖ ≤ C*D := by
    have hb : ‖physicalMarkedEffectiveSlots mark hm r₀ U s i ω‖ ≤ D := by
      unfold physicalMarkedEffectiveSlots
      split
      · exact hJ s hs ω
      · exact hV s hs ω
    exact (hKer _ _).trans (mul_le_mul_of_nonneg_left hb hC)
  let H := cutoffHeatLog m hr s
  let B₀ := 1+D+C*D+C*(D*‖H‖*D)
  have hB₀ : 1 ≤ B₀ := by
    dsimp only [B₀]
    have h₁ := mul_nonneg hC hD
    have h₂ : 0 ≤ C*(D*‖H‖*D) := by positivity
    linarith
  have hDB : D ≤ B₀ := by
    have h₁ := mul_nonneg hC hD
    have h₂ : 0 ≤ C*(D*‖H‖*D) := by positivity
    dsimp only [B₀]
    linarith
  have hXB : C*D ≤ B₀ := by
    have h₂ : 0 ≤ C*(D*‖H‖*D) := by positivity
    dsimp only [B₀]
    linarith
  let Y (i : I) (A B : Ω → UnitTorusOperator) (ω : Ω) := physicalHeatSmoothedKernel ht
    (A ω*H*B ω) (x (i,false),x (i,true))
  have hProduct (i : I) (A B : Ω → UnitTorusOperator)
      (hAm : ∀ u, Measurable (fun ω ↦ A ω u)) (hBm : ∀ u, Measurable (fun ω ↦ B ω u))
      (hAb : ∀ ω, ‖A ω‖ ≤ D) (hBb : ∀ ω, ‖B ω‖ ≤ D) :
      Measurable (Y i A B) ∧ (∀ ω, ‖Y i A B ω‖ ≤ B₀) ∧
      uvOrderedCumulant P (update X i (Y i A B)) = S i A B := by
    haveI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
    have hProd (u : UnitTorusL2) : Measurable (fun ω ↦ (A ω*H*B ω) u) :=
      measurable_operator_apply_random A hAm (H.measurable.comp (hBm u))
    have hYm : Measurable (Y i A B) :=
      measurable_kernelPair hProd (physicalHeatVector ht (x (i,false))) (physicalHeatVector ht (x (i,true)))
    refine ⟨hYm,?_,?_⟩
    · intro ω
      have hb : ‖A ω*H*B ω‖ ≤ D*‖H‖*D :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hAb ω) (norm_nonneg _))) (hBb ω) (norm_nonneg _)
          (mul_nonneg hD (norm_nonneg _)))
      refine (hKer _ _).trans ((mul_le_mul_of_nonneg_left hb hC).trans ?_)
      have h := mul_nonneg hC hD
      dsimp only [B₀]
      linarith
    · exact physicalCumulant_updated_cutoffHeatLog_split P hr hα hα' s (zero_le_one.trans hB₀)
        X i A B (x (i,false)) (x (i,true)) hXm (fun j ω ↦ (hXb j ω).trans hXB)
        hAm hBm (fun ω ↦ (hAb ω).trans hDB) (fun ω ↦ (hBb ω).trans hDB)
  have hDeriv := physicalMarkedHeatCumulant_hasDerivAt P hm hr ht hδ hM hD U hU hApply
    hUnit hV hJ hH mark x
  apply hDeriv.congr_deriv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = mark
  · have hL := hProduct i J V hJm hVm (hJ s hs) (hV s hs)
    have hR := hProduct i V J hVm hJm (hV s hs) (hJ s hs)
    have he : physicalHeatCumulant P ht (physicalMarkedGeneratorSlots mark hm hr U s i) x =
        uvOrderedCumulant P (update X i (Y i J V+Y i V J)) := by
      unfold physicalHeatCumulant physicalMarkedGeneratorSlots
      congr 1
      funext j ω
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self,if_pos hi,Pi.add_apply,Y,physicalHeatSmoothedKernel,
          ContinuousLinearMap.add_apply,inner_add_right]
        rfl
      · simp only [Function.update_of_ne hj,X]
    rw [if_pos hi,he,uvOrderedCumulant_update_add_bounded (p := P) hB₀ X i _ _ hXm hL.1 hR.1
      (fun j ω ↦ (hXb j ω).trans hXB) hL.2.1 hR.2.1,hL.2.2,hR.2.2]
  · have he : physicalHeatCumulant P ht (physicalMarkedGeneratorSlots mark hm hr U s i) x =
        uvOrderedCumulant P (update X i (Y i V V)) := by
      unfold physicalHeatCumulant physicalMarkedGeneratorSlots
      congr 1
      funext j ω
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self,if_neg hi,Y]
        rfl
      · simp only [Function.update_of_ne hj,X]
    rw [if_neg hi,he,(hProduct i V V hVm hVm (hV s hs) (hV s hs)).2.2]

end FixedMass
