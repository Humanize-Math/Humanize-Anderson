import FixedMass.PhysicalCumulantMassDerivative
import FixedMass.PhysicalGeneratorMeasurable
import FixedMass.PhysicalBinaryMassByArity

/-! Continuity of the actual zero-mode masses and measurable bounded
derivatives on a closed screened interval. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalArityFullMass_closedInterval_regular {Ω : Type} [MeasurableSpace Ω]
    (k : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t a b M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    let F (s : Icc a b) := physicalArityFullMass P ht (ordinaryEffectivePath hm r₀ U s.1) k
    let G (s : Icc a b) := ∫ x : Fin k × Bool → UnitTorus,physicalFrozenCumulantGenerator P hm hr ht U x s.1
    Continuous F ∧ Measurable G ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖G s‖ ≤ C := by
  intro F G
  let S := Icc a b
  let X := Fin k × Bool → UnitTorus
  let V := ordinaryEffectivePath hm r₀ U
  let F' (u : ℝ) := physicalArityFullMass P ht (V u) k
  have hUnit (s : ℝ) (hs : s ∈ Icc a b) : ∀ ω, IsUnit (1 - U ω*cutoffGreenLog m hm r₀ s) := by
    obtain ⟨d,hd,h,_,_⟩ := hLocal s hs
    exact h s (Metric.mem_ball_self hd)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro s
    obtain ⟨d,hd,hU',hV',hT'⟩ := hLocal s.1 s.2
    have h : HasDerivAt F' (G s) s.1 :=
      physicalHeatCumulant_fullMass_hasDerivAt (I := Fin k) P hm hr ht hd hM hD U hU hApply
        hU' hV' hT'
    change ContinuousAt (F' ∘ fun u : S ↦ u.1) s
    exact h.continuousAt.comp (f := Subtype.val) continuous_subtype_val.continuousAt
  have hg : Measurable (fun z : S × X ↦ physicalFrozenCumulantGenerator P hm hr ht U z.2 z.1.1) :=
    measurable_physicalFrozenCumulantGenerator_closedInterval (I := Fin k) P hm hr ht hM U hU hApply hUnit
  have hG : Measurable G := hg.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C,hC,h⟩ := exists_physicalGenerator_uniform_bound (Fin k) ht hD
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  refine ⟨hF,hG,C,hC,?_⟩
  intro s
  obtain ⟨d,hd,hU',hV',hT'⟩ := hLocal s.1 s.2
  have hs : s.1 ∈ Metric.ball s.1 d := Metric.mem_ball_self hd
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hU' s.1 hs)
  have hB (x : X) : ‖physicalFrozenCumulantGenerator P hm hr ht U x s.1‖ ≤ C := by
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    exact h P (V s.1) _ (hT' s.1 hs) hVm (hV' s.1 hs) x
  exact (norm_integral_le_of_norm_le (integrable_const C) (.of_forall hB)).trans_eq (by simp)

end FixedMass
