import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace FixedMass

open MeasureTheory

/-- Every almost-everywhere property holds pointwise on a measurable full-measure set. -/
theorem exists_measurable_full_subset_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂μ, p ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂μ, ω ∈ E) ∧ (∀ ω ∈ E, p ω) := by
  let bad : Set Ω := {ω | ¬ p ω}
  let E := (toMeasurable μ bad)ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable μ bad).compl
  have hμ : μ (toMeasurable μ bad) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hp
  have hFull : ∀ᵐ ω ∂μ, ω ∈ E := by
    rw [ae_iff]
    simpa only [E, Set.mem_compl_iff, not_not, Set.setOf_mem_eq] using hμ
  refine ⟨E, hE, hFull, ?_⟩
  intro ω hω
  by_contra hn
  exact hω (subset_toMeasurable μ bad hn)

/-- Restriction to a measurable full-measure set preserves the original law under the
inclusion into the original sample space. -/
theorem exists_measurePreserving_subtype_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂μ, p ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ ω ∈ E, p ω) ∧
      MeasurePreserving (Subtype.val : E → Ω) (μ.comap Subtype.val) μ := by
  obtain ⟨E,hE,hFull,hTrue⟩ := exists_measurable_full_subset_of_ae hp
  refine ⟨E,hE,hTrue,⟨measurable_subtype_coe,?_⟩⟩
  rw [map_comap_subtype_coe hE, Measure.restrict_eq_self_of_ae_mem hFull]

end FixedMass
