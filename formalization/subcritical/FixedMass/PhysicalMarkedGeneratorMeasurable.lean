import FixedMass.PhysicalMarkedMeanGenerator
import FixedMass.PhysicalGeneratorMeasurable

/-! Joint measurability of the actual frozen marked generator along a
fixed screened interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurable_effectiveMarkedPath_apply_closedInterval {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hM : 0 ≤ M) (U : Ω → UnitTorusOperator)
    (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s)) (f : UnitTorusL2) :
    Measurable (fun q : Icc a b × Ω => effectiveMarked (cutoffGreenLog m hm r₀ q.1.1) (U q.2) f) := by
  let F (s : Icc a b) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s.1) (U ω) f
  have hCont (ω : Ω) : Continuous (fun s : Icc a b => F s ω) := by
    rw [continuous_iff_continuousAt]
    intro s
    have h := (effective_marked_log_derivative hm hr (hUnit s.1 s.2 ω)).continuousAt
    have hOp : ContinuousAt (fun u : Icc a b => effectiveMarked (cutoffGreenLog m hm r₀ u.1) (U ω)) s :=
      h.comp continuous_subtype_val.continuousAt
    exact (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.comp hOp
  have hF (s : Icc a b) : Measurable (F s) := by
    have hK := cutoffGreenPath_of_pos hm (cutoffTime_pos hr s.1)
    have h := hUnit s.1 s.2
    simp only [cutoffGreenLog,hK] at h
    simpa only [F,cutoffGreenLog,hK] using measurable_effectiveMarked_apply U hM hU hApply hm
      (cutoffTime_pos hr s.1) h f
  exact measurable_uncurry_of_continuous_of_measurable hCont hF

set_option maxHeartbeats 1300000 in
theorem measurable_physicalMarkedOneGenerator_closedInterval {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hM : 0 ≤ M) (U : Ω → UnitTorusOperator)
    (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s)) (f : UnitTorusL2) :
    Measurable (fun q : Icc a b × Ω => physicalMarkedOneGenerator
      (ordinaryEffectivePath hm r₀ U q.1.1) (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ q.1.1) (U ω))
        (cutoffHeatLog m hr q.1.1) q.2 f) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let W := Icc a b × Ω
  let V (q : W) := ordinaryEffectivePath hm r₀ U q.1.1 q.2
  let J (q : W) := effectiveMarked (cutoffGreenLog m hm r₀ q.1.1) (U q.2)
  let H (q : W) := cutoffHeatLog m hr q.1.1
  have hV (f : UnitTorusL2) : Measurable (fun q => V q f) :=
    measurable_ordinaryEffectivePath_apply_closedInterval hm hr hM U hU hApply hUnit f
  have hJ (f : UnitTorusL2) : Measurable (fun q => J q f) :=
    measurable_effectiveMarkedPath_apply_closedInterval hm hr hM U hU hApply hUnit f
  have hH : Measurable H := by
    have hEq : H = deriv (cutoffGreenLog m hm r₀) ∘ (fun q : W => q.1.1) := funext fun q =>
      (hasDerivAt_cutoffGreenLog hm hr q.1.1).deriv.symm
    rw [hEq]
    exact (measurable_deriv _).comp (measurable_subtype_coe.comp measurable_fst)
  have hHa (f : UnitTorusL2) : Measurable (fun q => H q f) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 f).measurable.comp hH
  exact (measurable_operator_apply_random J hJ (measurable_operator_apply_random H hHa (hV f))).add
    (measurable_operator_apply_random V hV (measurable_operator_apply_random H hHa (hJ f)))

end FixedMass
