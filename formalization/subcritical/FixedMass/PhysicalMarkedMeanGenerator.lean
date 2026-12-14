import FixedMass.PhysicalMarkedMeanSourceNorm
import FixedMass.PhysicalCumulantTransport

/-! The projected marked one-slot generator at a later heat radius,
with the quadratic radius gain. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedOneGenerator {Ω : Type*} (V J : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (ω : Ω) : UnitTorusOperator := J ω*H*V ω+V ω*H*J ω

set_option maxHeartbeats 2600000 in
theorem physicalMarkedMeanGenerator_eq_relativeSources {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α s δ M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω => U ω u))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
    (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let K := physicalResidualConnector m α τ
    let V := ordinaryEffectivePath hm r₀ U s
    let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
    let A (F : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (F ω) z ∂P
    let C (F G : Ω → UnitTorusOperator) := physicalRelativeCumulant P ht (![F,G] : Fin 2 → _) coarseCovarianceOrder
    (∀ a z, A V (a+z.1,a+z.2) = A V z) → (∀ a z, A J (a+z.1,a+z.2) = A J z) →
    physicalRelativeCumulant P ht (fun _ : Fin 1 => physicalMarkedOneGenerator V J (cutoffHeatLog m hr s)) physicalMeanEndpointOrder =
      markedMeanRelativeSource (C J V) (A J) (A V) K+markedMeanRelativeSource (C V J) (A V) (A J) K := by
  intro τ ht K V J A C hStaV hStaJ
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s hs)
  have hJm (u : UnitTorusL2) : Measurable (fun ω => J ω u) := by
    have hK := cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
    have h := hUnit s hs
    simp only [cutoffGreenLog,hK] at h
    simpa only [J,cutoffGreenLog,hK] using measurable_effectiveMarked_apply U hM hU hApply hm
      (cutoffTime_pos hr s) h u
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (cutoffTime_pos hr s))))
  have hKe (z : UnitTorus) : K (-z) = K z := by
    dsimp only [K,physicalResidualConnector]
    rw [compactTorusHeat4_even]
  funext y
  let x := Fin.cons (α := fun _ => UnitTorus) 0 y ∘ physicalMeanEndpointOrder
  have hLine := physicalMarkedHeatCumulant_hasDerivAt P hm hr ht hδ hM hD U hU hApply
    hUnit hV hJ hH (0 : Fin 1) x
  have hSplit := physicalMarkedMeanHeatKernel_hasDerivAt_two_splits P hm hr hα hα' hδ hM hD U hU hApply
    hUnit hV hJ hH y
  have hEff (v : ℝ) : physicalMarkedEffectiveSlots (0 : Fin 1) hm r₀ U v =
      fun (_ : Fin 1) ω => effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω) := by
    funext i ω
    rw [physicalMarkedEffectiveSlots,if_pos (Subsingleton.elim i 0)]
  have hGen : physicalMarkedGeneratorSlots (0 : Fin 1) hm hr U s 0 =
      fun _ : Fin 1 => physicalMarkedOneGenerator V J (cutoffHeatLog m hr s) := by
    funext i ω
    rw [Subsingleton.elim i (0:Fin 1)]
    simp only [physicalMarkedGeneratorSlots,Function.update_self,if_pos rfl,if_true,V,J,physicalMarkedOneGenerator]
  simp only [physicalRelativeCumulant] at hSplit
  simp only [hEff,Fin.sum_univ_one,hGen] at hLine
  have hEq := hLine.unique hSplit
  have hJV := physicalMarkedMeanAttachment_eq_relativeSource P ht hD J V hJm hVm (hJ s hs) (hV s hs) K hK hKe y hStaV
  have hVJ := physicalMarkedMeanAttachment_eq_relativeSource P ht hD V J hVm hJm (hV s hs) (hJ s hs) K hK hKe y hStaJ
  exact hEq.trans (congrArg₂ (· + ·) hJV hVJ)

set_option maxHeartbeats 2100000 in
theorem exists_physicalMarkedMeanGenerator_projected_scaleTransport {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsFiniteMeasure P] {r R M D : ℝ} (hr : 0 < r) (hrR : r < R)
      (hM : 0 ≤ M) (hD : 0 ≤ D) (V J : Ω → UnitTorusOperator) (H : UnitTorusOperator)
      (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
      (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ D),
      let ta := mul_pos hα (sq_pos_of_pos hr)
      let tb := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      let X (_ : Fin 1) := physicalMarkedOneGenerator V J H
      let e := physicalMeanEndpointOrder
      (∀ a z, physicalHeatCumulant P ta X ((a+·) ∘ z) = physicalHeatCumulant P ta X z) →
      (∀ z, physicalRelativeCumulant P ta X e (-z) = physicalRelativeCumulant P ta X e z) →
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*R^2) (physicalRelativeCumulant P tb X e)) ≤
        C*(r/R)^2*scaledCumulantNorm 0 r (removeCumulantDiagonal (α*r^2) (physicalRelativeCumulant P ta X e)) := by
  obtain ⟨C,hC,h⟩ := physicalRelativeCumulant_projected_scaleTransport_uniform hα 1
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r R M D hr hrR hM hD V J H hV hJ hVb hJb ta tb X e hSta hEven
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let B := D*‖H‖*M+M*‖H‖*D
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hXm (i : Fin 1) (f : UnitTorusL2) : Measurable (fun ω => X i ω f) :=
    (measurable_operator_apply_random J hJ (H.measurable.comp (hV f))).add
      (measurable_operator_apply_random V hV (H.measurable.comp (hJ f)))
  have hXb (i : Fin 1) (ω : Ω) : ‖X i ω‖ ≤ B := (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hJb ω) (norm_nonneg _)))
      (hVb ω) (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hVb ω) (norm_nonneg _)))
      (hJb ω) (norm_nonneg _) (by positivity))))
  simpa only [zpow_zero,mul_one] using h P hr hrR hB X hXm hXb e 0 hSta hEven

end FixedMass
