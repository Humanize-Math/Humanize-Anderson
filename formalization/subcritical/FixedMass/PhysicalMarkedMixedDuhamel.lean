import FixedMass.PhysicalMarkedMixedIntervalSource
import FixedMass.CumulantClockDuhamel
import FixedMass.PhysicalHeatCumulantContinuous

/-! Weighted Duhamel for the exact physical marked covariance
after subtracting its two leading free-tree attachments. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem integrable_physicalMarkedMixedClockDefect_of_bounded {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hI : ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s))
    (hVb : ∀ ω, ‖ordinaryEffectivePath hm r₀ U s ω‖ ≤ D)
    (hJb : ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)‖ ≤ D) :
    Integrable (physicalMarkedMixedClockDefect (r₀ := r₀) P hm ht U s) := by
  let Z := Fin 3 → UnitTorus
  let V := ordinaryEffectivePath hm r₀ U s
  let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let A := physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply hI
  have hJm (f : UnitTorusL2) : Measurable (fun ω => J ω f) := by
    change Measurable (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω) f)
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)]
    exact measurable_effectiveMarked_total_apply U hM hU hApply m (cutoffTime r₀ s) hm (cutoffTime_pos hr s) f
  have hAEq (i : Fin 2) : A i = if i=0 then J else V := by
    funext ω
    change physicalMarkedEffectiveSlots (0:Fin 2) hm r₀ U s i ω = (if i=0 then J else V) ω
    by_cases h : i=0
    · simp only [physicalMarkedEffectiveSlots,if_pos h,J]
    · simp only [physicalMarkedEffectiveSlots,if_neg h,V]
  have hA (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => A i ω f) := by
    by_cases h : i=0
    · rw [hAEq,if_pos h]
      exact hJm f
    · rw [hAEq,if_neg h]
      exact hVm f
  have hAb (i : Fin 2) (ω : Ω) : ‖A i ω‖ ≤ D := by
    by_cases h : i=0
    · rw [hAEq,if_pos h]
      exact hJb ω
    · rw [hAEq,if_neg h]
      exact hVb ω
  let e (z : Z) := Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder
  have he : Continuous e := by
    apply continuous_pi
    intro j
    change Continuous (fun z : Z => Fin.cons (α := fun _ => UnitTorus) 0 z (coarseCovarianceOrder j))
    cases coarseCovarianceOrder j using Fin.cases with
    | zero => exact continuous_const
    | succ k => exact continuous_apply k
  have hPC : Continuous (physicalRelativeCumulant P ht A coarseCovarianceOrder) := by
    change Continuous ((physicalHeatCumulant P ht A) ∘ e)
    exact (continuous_physicalHeatCumulant_of_operator_bound P ht hD A hA hAb).comp he
  have hP : Integrable (physicalRelativeCumulant P ht A coarseCovarianceOrder) :=
    hPC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW : Continuous (physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ s)) := by
    let F (z : ℝ × Z) := physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ z.1) z.2
    let p (z : Z) := (s,z)
    have hF : Continuous F := (physicalMarkedMixedTree_joint_continuous hr ht true).1
    have hp : Continuous p := continuous_const.prodMk continuous_id
    change Continuous (F ∘ p)
    exact hF.comp hp
  let b₀ := physicalArityFullMass P ht V 2
  let j₀ := physicalMarkedClockMass P (r₀ := r₀) hm U s
  change Integrable (fun z : Z => physicalRelativeCumulant P ht A coarseCovarianceOrder z-
    (b₀*j₀)*physicalMarkedMixedTreeFixedHeat true t (cutoffTime r₀ s) z)
  exact hP.sub ((hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (b₀*j₀))

set_option maxHeartbeats 1500000 in
theorem physicalMarkedMixedClockDefect_weighted_duhamel {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t a b M D R : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hR : 0 < R) (hab : a ≤ b)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U ω)‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    let F := physicalMarkedMixedClockDefect (r₀ := r₀) P hm ht U
    let G := physicalMarkedMixedClockDefectSource P hm hr ht U
    let N := scaledCumulantNorm (-2) R (n := 3)
    (∀ z, F b z = F a z+∫ s in Ioc a b,G s z) ∧
      IntegrableOn (fun s => N (G s)) (Ioc a b) ∧
      N (F b) ≤ N (F a)+∫ s in Ioc a b,N (G s) := by
  intro F G N
  obtain ⟨hG,hGB⟩ := physicalMarkedMixedClockDefectSource_closedInterval_regular
    P hm hr ht hM hD U hU hApply hLocal
  obtain ⟨d,hd,hI,hV,hJ,_⟩ := hLocal a ⟨le_rfl,hab⟩
  have ha : a ∈ Metric.ball a d := Metric.mem_ball_self hd
  have hFa : Integrable (F a) :=
    integrable_physicalMarkedMixedClockDefect_of_bounded P hm hr ht hM hD U hU hApply (hI a ha) (hV a ha) (hJ a ha)
  exact scaledCumulantNorm_clockDuhamel hR hab (-2) F G hFa hG hGB (fun s hs z => by
    obtain ⟨d,hd,hI,hV,hJ,hH⟩ := hLocal s hs
    exact physicalMarkedMixedClockDefect_hasDerivAt P hm hr ht hd hM hD U hU hApply hI hV hJ hH z)

end FixedMass
