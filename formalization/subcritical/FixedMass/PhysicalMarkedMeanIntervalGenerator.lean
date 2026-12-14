import FixedMass.PhysicalMarkedGeneratorMeasurable

/-! Fixed observation heat for the actual one-slot marked generator
over a closed physical screening interval. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMeanFrozenGeneratorAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (U : Ω → UnitTorusOperator) (s : ℝ) (z : Fin 1 → UnitTorus) : ℂ :=
  let V := ordinaryEffectivePath hm r₀ U s
  let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let G := physicalMarkedOneGenerator V J (cutoffHeatLog m hr s)
  physicalRelativeCumulant P ht (fun _ : Fin 1 => G) physicalMeanEndpointOrder z

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMean_heat_hasDerivAt_frozen {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s d M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hI : ∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ u))
    (hV : ∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D)
    (hJ : ∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U ω)‖ ≤ D)
    (hH : ∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D) (z : Fin 1 → UnitTorus) :
    HasDerivAt
      (fun v => physicalRelativeCumulant P ht
        (fun (_ : Fin 1) ω => effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)) physicalMeanEndpointOrder z)
      (physicalMarkedMeanFrozenGeneratorAt P hm hr ht U s z) s := by
  let x := Fin.cons (α := fun _ => UnitTorus) 0 z ∘ physicalMeanEndpointOrder
  have h := physicalMarkedHeatCumulant_hasDerivAt P hm hr ht hd hM hD U hU hApply hI hV hJ hH (0 : Fin 1) x
  have hEff (v : ℝ) : physicalMarkedEffectiveSlots (0 : Fin 1) hm r₀ U v =
      fun (_ : Fin 1) ω => effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω) := by
    funext i ω
    rw [physicalMarkedEffectiveSlots,if_pos (Subsingleton.elim i 0)]
  have hGen : physicalMarkedGeneratorSlots (0 : Fin 1) hm hr U s 0 =
      fun _ : Fin 1 => physicalMarkedOneGenerator (ordinaryEffectivePath hm r₀ U s)
        (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)) (cutoffHeatLog m hr s) := by
    funext i ω
    rw [Subsingleton.elim i (0:Fin 1)]
    simp only [physicalMarkedGeneratorSlots,Function.update_self,if_true,if_pos rfl,physicalMarkedOneGenerator]
  simpa only [physicalMarkedMeanFrozenGeneratorAt,physicalRelativeCumulant,hEff,Fin.sum_univ_one,hGen,x] using h

set_option maxHeartbeats 1650000 in
theorem measurable_physicalMarkedMeanFrozenGenerator_closedInterval {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t a b M : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hM : 0 ≤ M)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s)) :
    Measurable (fun q : Icc a b × (Fin 1 → UnitTorus) =>
      physicalMarkedMeanFrozenGeneratorAt P hm hr ht U q.1.1 q.2) := by
  let S := Icc a b
  let Z := Fin 1 → UnitTorus
  let A (q : S × Ω) := physicalMarkedOneGenerator (ordinaryEffectivePath hm r₀ U q.1.1)
    (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ q.1.1) (U ω)) (cutoffHeatLog m hr q.1.1) q.2
  have hA (f : UnitTorusL2) : Measurable (fun q => A q f) :=
    measurable_physicalMarkedOneGenerator_closedInterval hm hr hM U hU hApply hUnit f
  let B (q : (S × Z) × Ω) : (UnitTorus × UnitTorus) × (S × Ω) := ((0,q.1.2 0),(q.1.1,q.2))
  have hB : Measurable B := (measurable_const.prodMk ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst))).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let T (q : (S × Z) × Ω) := physicalHeatSmoothedKernel ht (A (B q).2) (B q).1
  have hT : Measurable T := (measurable_physicalHeatKernelField ht A hA).comp hB
  have hEq : (fun q : S × Z => physicalMarkedMeanFrozenGeneratorAt P hm hr ht U q.1.1 q.2) =
      fun q => ∫ ω,T (q,ω) ∂P := by
    funext q
    change physicalRelativeCumulant P ht (fun _ : Fin 1 => fun ω => A (q.1,ω)) physicalMeanEndpointOrder q.2 =
      ∫ ω,physicalHeatSmoothedKernel ht (A (q.1,ω)) (0,q.2 0) ∂P
    exact physicalRelativeCumulant_mean_eq_expectedHeatKernel P ht (fun ω => A (q.1,ω)) q.2
  rw [hEq]
  exact hT.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1300000 in
theorem exists_norm_physicalMarkedMeanFrozenGenerator_le {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : ℝ}, 0 ≤ D → ∀ (U : Ω → UnitTorusOperator) (s : ℝ),
      (∀ ω, ‖ordinaryEffectivePath hm r₀ U s ω‖ ≤ D) →
      (∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)‖ ≤ D) →
      ‖cutoffHeatLog m hr s‖ ≤ D →
      ∀ z, ‖physicalMarkedMeanFrozenGeneratorAt P hm hr ht U s z‖ ≤ B*D^3 := by
  obtain ⟨B,hB,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  refine ⟨2*B,by positivity,?_⟩
  intro D hD U s hV hJ hH z
  let V := ordinaryEffectivePath hm r₀ U s
  let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let G := physicalMarkedOneGenerator V J (cutoffHeatLog m hr s)
  have hProd (S T : UnitTorusOperator) (hS : ‖S‖ ≤ D) (hT : ‖T‖ ≤ D) :
      ‖S*cutoffHeatLog m hr s*T‖ ≤ D^3 :=
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hS hH (norm_nonneg _) hD))
      hT (norm_nonneg _) (mul_nonneg hD hD))).trans_eq (by ring)
  have hGb (ω : Ω) : ‖G ω‖ ≤ 2*D^3 :=
    ((norm_add_le _ _).trans (add_le_add (hProd _ _ (hJ ω) (hV ω)) (hProd _ _ (hV ω) (hJ ω)))).trans_eq (by ring)
  change ‖physicalRelativeCumulant P ht (fun _ : Fin 1 => G) physicalMeanEndpointOrder z‖ ≤ _
  rw [physicalRelativeCumulant_mean_eq_expectedHeatKernel]
  have h (ω : Ω) : ‖physicalHeatSmoothedKernel ht (G ω) (0,z 0)‖ ≤ B*(2*D^3) :=
    (hKer _ _).trans (mul_le_mul_of_nonneg_left (hGb ω) hB)
  have hInt := norm_integral_le_of_norm_le_const (μ := P) (.of_forall h)
  exact (by simpa only [measureReal_univ_eq_one,mul_one] using hInt :
    ‖∫ ω,physicalHeatSmoothedKernel ht (G ω) (0,z 0) ∂P‖ ≤ B*(2*D^3)).trans_eq (by ring)

end FixedMass
