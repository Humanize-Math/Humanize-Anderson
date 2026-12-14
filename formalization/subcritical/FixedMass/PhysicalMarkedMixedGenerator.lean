import FixedMass.PhysicalMarkedPairSplit
import FixedMass.CumulantConnectors
import FixedMass.PhysicalCovarianceAnchor

/-! The exact three physical insertions in the derivative of the
two-slot cumulant with one marked slot. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 1300000 in
theorem physicalHeatCumulant_update_add_of_operatorBound {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (U : I → Ω → UnitTorusOperator) (A D : Ω → UnitTorusOperator) (i : I)
    (hU : ∀ j f, Measurable (fun ω => U j ω f))
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hD : ∀ f, Measurable (fun ω => D ω f))
    (hUb : ∀ j ω, ‖U j ω‖ ≤ B) (hAb : ∀ ω, ‖A ω‖ ≤ B) (hDb : ∀ ω, ‖D ω‖ ≤ B)
    (x : I × Bool → UnitTorus) :
    physicalHeatCumulant P ht (Function.update U i (fun ω => A ω+D ω)) x =
      physicalHeatCumulant P ht (Function.update U i A) x+physicalHeatCumulant P ht (Function.update U i D) x := by
  let K (j : I) (V : Ω → UnitTorusOperator) (ω : Ω) :=
    physicalHeatSmoothedKernel ht (V ω) (x (j,false),x (j,true))
  let X (j : I) := K j (U j)
  have hK (j : I) (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω => V ω f)) : Measurable (K j V) := by
    change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω => physicalHeatSmoothedKernel ht (V z.2) z.1) ∘
      (fun ω : Ω => ((x (j,false),x (j,true)),ω)))
    exact (measurable_physicalHeatKernelField ht V hV).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hKb (j : I) (V : Ω → UnitTorusOperator) (hV : ∀ ω, ‖V ω‖ ≤ B) (ω : Ω) :
      ‖K j V ω‖ ≤ 1+C*B :=
    ((hKer (V ω) _).trans (mul_le_mul_of_nonneg_left (hV ω) hC)).trans (le_add_of_nonneg_left zero_le_one)
  have hQ (V : Ω → UnitTorusOperator) :
      physicalHeatCumulant P ht (Function.update U i V) x = uvOrderedCumulant P (Function.update X i (K i V)) := by
    unfold physicalHeatCumulant
    congr 1
    funext j ω
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,K]
    · simp only [Function.update_of_ne hj,X,K]
  rw [hQ,hQ,hQ]
  have hAdd : K i (fun ω => A ω+D ω) = K i A+K i D := by
    funext ω
    simp only [K,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,inner_add_right,Pi.add_apply]
  rw [hAdd]
  exact uvOrderedCumulant_update_add_bounded (p := P) (le_add_of_nonneg_right (mul_nonneg hC hB))
    X i (K i A) (K i D) (fun j => hK j (U j) (hU j)) (hK i A hA) (hK i D hD)
    (fun j => hKb j (U j) (hUb j)) (hKb i A hAb) (hKb i D hDb)

def physicalMarkedMixedInsertion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V J A B : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (i : Fin 2) (z : Fin 3 → UnitTorus) : ℂ :=
  physicalRelativeCumulant P ht (Function.update (![J,V] : Fin 2 → _) i (fun ω => A ω*H*B ω))
    coarseCovarianceOrder z

set_option maxHeartbeats 1900000 in
theorem physicalMarkedMixedPair_hasDerivAt_insertions {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ t s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
    (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D)
    (z : Fin 3 → UnitTorus) :
    let V := ordinaryEffectivePath hm r₀ U s
    let J (v : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)
    let H := cutoffHeatLog m hr s
    HasDerivAt (fun v => physicalRelativeCumulant P ht (physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U v) coarseCovarianceOrder z)
      (physicalMarkedMixedInsertion P ht V (J s) (J s) V H 0 z+
        physicalMarkedMixedInsertion P ht V (J s) V (J s) H 0 z+
        physicalMarkedMixedInsertion P ht V (J s) V V H 1 z) s := by
  intro V J H
  let x := Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder
  let W : Fin 2 → Ω → UnitTorusOperator := ![J s,V]
  let A (ω : Ω) := J s ω*H*V ω
  let B (ω : Ω) := V ω*H*J s ω
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s hs)
  have hJm (u : UnitTorusL2) : Measurable (fun ω => J s ω u) := by
    have hK := cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
    have h := hUnit s hs
    simp only [cutoffGreenLog,hK] at h
    simpa only [J,cutoffGreenLog,hK] using measurable_effectiveMarked_apply U hM hU hApply hm
      (cutoffTime_pos hr s) h u
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hAm (f : UnitTorusL2) : Measurable (fun ω => A ω f) :=
    measurable_operator_apply_random (J s) hJm (H.measurable.comp (hVm f))
  have hBm (f : UnitTorusL2) : Measurable (fun ω => B ω f) :=
    measurable_operator_apply_random V hVm (H.measurable.comp (hJm f))
  let C := D+D*‖H‖*D
  have hC : D ≤ C := le_add_of_nonneg_right (by positivity)
  have hWm (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => W i ω f) := by
    fin_cases i
    · exact hJm f
    · exact hVm f
  have hWb (i : Fin 2) (ω : Ω) : ‖W i ω‖ ≤ C := by
    fin_cases i
    · exact (hJ s hs ω).trans hC
    · exact (hV s hs ω).trans hC
  have hProd (S T : UnitTorusOperator) (hS : ‖S‖ ≤ D) (hT : ‖T‖ ≤ D) :
      ‖S*H*T‖ ≤ C := ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _)))
          hT (norm_nonneg _) (by positivity))).trans (le_add_of_nonneg_left hD)
  have hAdd := physicalHeatCumulant_update_add_of_operatorBound P ht (hD.trans hC) W A B 0 hWm hAm hBm hWb
    (fun ω => hProd _ _ (hJ s hs ω) (hV s hs ω))
    (fun ω => hProd _ _ (hV s hs ω) (hJ s hs ω)) x
  have hW : physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s = W := by
    funext i ω
    fin_cases i
    · change physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s 0 ω = J s ω
      simp [physicalMarkedEffectiveSlots,J]
    · change physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s 1 ω = V ω
      simp [physicalMarkedEffectiveSlots,V]
  have h0 : physicalMarkedGeneratorSlots (0:Fin 2) hm hr U s 0 = Function.update W 0 (fun ω => A ω+B ω) := by
    simp only [physicalMarkedGeneratorSlots,hW,if_pos rfl,if_true,A,B,H,V,J] <;> rfl
  have h1 : physicalMarkedGeneratorSlots (0:Fin 2) hm hr U s 1 = Function.update W 1 (fun ω => V ω*H*V ω) := by
    simp only [physicalMarkedGeneratorSlots,hW,if_neg (by norm_num : (1:Fin 2) ≠ 0),H,V] <;> rfl
  have h := physicalMarkedHeatCumulant_hasDerivAt P hm hr ht hδ hM hD U hU hApply hUnit hV hJ hH (0:Fin 2) x
  simp only [Fin.sum_univ_two,h0,h1] at h
  convert h using 1
  change (physicalHeatCumulant P ht (Function.update W 0 A) x+
    physicalHeatCumulant P ht (Function.update W 0 B) x)+
    physicalHeatCumulant P ht (Function.update W 1 (fun ω => V ω*H*V ω)) x =
      physicalHeatCumulant P ht (Function.update W 0 (fun ω => A ω+B ω)) x+
      physicalHeatCumulant P ht (Function.update W 1 (fun ω => V ω*H*V ω)) x
  exact congrArg (· + physicalHeatCumulant P ht (Function.update W 1 (fun ω => V ω*H*V ω)) x) hAdd.symm

end FixedMass
