import FixedMass.Main
import FixedMass.QuadraticTightnessProkhorov

/-!
# Joint convergence from sequential compact containment

The compact-containment proof is applied along each sequence of cutoffs
tending to zero. On such a sequence it also gives subsequential compactness
of each finite coordinate projection.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace FixedMass

noncomputable section

variable {E ι : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]

/-- Weak convergence follows once compact containment is proved on every
sequence. The required finite-dimensional subsequences follow from the
same compact sets and the Euclidean compactness theorem. -/
theorem joint_law_of_positive_probes_of_sequence_compact {l : Filter ι} [l.IsCountablyGenerated]
    {π : E → ℕ → ℝ} (hπ : Continuous π) (hInj : Injective π)
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hCompact : ∀ s : ℕ → ι, Tendsto s atTop l →
      ∀ δ > (0 : ℝ≥0∞), ∃ K : Set E, IsCompact K ∧ (ν : Measure E) Kᶜ ≤ δ ∧
        ∀ n, (μ (s n) : Measure E) Kᶜ ≤ δ)
    (hExp : ∀ (n : ℕ) (j : Fin n) (a : ℝ), 0 < a →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (a * |x j|))
        (vectorLaw ν hπ n : Measure _))
    (hChar : ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      Tendsto (fun i ↦ charFun (vectorLaw (μ i) hπ n : Measure _) t) l
        (𝓝 (charFun (vectorLaw ν hπ n : Measure _) t))) :
    Tendsto μ l (𝓝 ν) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  let μs (k : ℕ) := μ (s k)
  have hC : CommonCompactContainment atTop μs ν := by
    intro δ hδ
    obtain ⟨K, hK, hν, hμ⟩ := hCompact s hs δ hδ
    exact ⟨K, hK, hν, Eventually.of_forall hμ⟩
  have hF : FiniteLawCompactness atTop hπ μs := by
    intro n q _
    let ξ := vectorCoordinates π n
    have hξ : Continuous ξ := continuous_vectorCoordinates hπ n
    have hT (δ : ℝ≥0∞) (hδ : 0 < δ) :
        ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧
          ∀ j, (vectorLaw (μs (q j)) hπ n : Measure _) Kᶜ ≤ δ := by
      obtain ⟨K, hK, _, hμ⟩ := hCompact s hs δ hδ
      refine ⟨ξ '' K, hK.image hξ, fun j ↦ ?_⟩
      change ((μs (q j) : Measure E).map ξ) (ξ '' K)ᶜ ≤ δ
      rw [Measure.map_apply hξ.measurable (hK.image hξ).isClosed.measurableSet.compl]
      have hsub : ξ ⁻¹' (ξ '' K)ᶜ ⊆ Kᶜ := by
        intro x hx hxK
        exact hx ⟨x, hxK, rfl⟩
      exact (measure_mono hsub).trans (hμ (q j))
    obtain ⟨k, hk, η, hη⟩ := euclideanProbabilityMeasure_tendsto_subseq
      (fun j ↦ vectorLaw (μs (q j)) hπ n) hT
    exact ⟨k, η, hk, hη⟩
  exact joint_law_of_positive_probes hπ hInj hC hF hExp
    (fun n t ht ↦ (hChar n t ht).comp hs)

end
end FixedMass
