import PAM4D.UVOrderedDiagramCount

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

noncomputable section

namespace PAM4D

private theorem uvOrderedPhysicalDiagram_term_bound {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)]
    {n : ℕ} (P : ℕ) {u m : ℂ} {δ : ℝ} {φ : Coordinates 4 → ℝ}
    (hJ : ∀ e, Measurable (physicalUVDiagramKernel4 L u m δ φ e))
    (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root})
    (ℓ : V → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ))
    (hMass : uvFullDiagramMass volume (P : ℝ) (Sum.inr root) (uvChainMandatoryEdges ℓ)
      (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ) (physicalUVDiagramKernel4 L u m δ φ) 0 < ∞) :
    let F := uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p
    let w := uvExteriorWeight P (n := n) (L := L)
    Integrable F ∧ Integrable (fun ζ => w ζ * ‖F ζ‖) ∧ uvWeightedL1 volume w F ≤
      (uvFullDiagramMass volume (P : ℝ) (Sum.inr root) (uvChainMandatoryEdges ℓ)
        (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ) (physicalUVDiagramKernel4 L u m δ φ) 0).toReal := by
  exact uvOrderedAnchoredDiagramProfile_integrable_weighted P (Sum.inr root) (uvChainExteriorRest ℓ root)
    (ord.trans (uvChainExteriorRest_equiv ℓ root).symm)
    (uvChainMandatoryEdges ℓ) (uvChainCovarianceEdges ℓ p) (uvChainEdgeKind ℓ)
    (physicalUVDiagramKernel4 L u m δ φ) hJ hMass

/-- Counted weighted norm for the class whose endpoint order is independent
    of the word. The class uses the same slot labels as the stochastic cumulant. -/
theorem uvArityOrderedDiagramClass_integrable_weighted_le (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {k j d : ℕ}, 0 < 2 * j + d → 0 < k →
      ∀ (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
        (a : UVOrderedDiagramIndex (2 * j + d) k j → ℂ),
        (∀ i ∈ uvOrderedConnectedDiagrams (2 * j + d) j root.1, ‖a i‖ ≤ h ^ j * q ^ d) →
        let S (ζ : Fin (k * 2 - 1) → PAMTorus L) :=
          ∑ i ∈ uvOrderedConnectedDiagrams (2 * j + d) j root.1,
            a i * uvArityOrderedPhysicalDiagram4 u m δ φ root ord i.1.1 i.2.2.1 ζ
        Integrable S ∧ Integrable (fun ζ => uvExteriorWeight P ζ * ‖S ζ‖) ∧
          uvWeightedL1 volume (uvExteriorWeight P) S ≤ uvDiagramMajorant (4 * B ^ 2) h q k j d := by
  obtain ⟨C, hBound⟩ := physicalUnitChainWickDiagram_bound P hκ hφ hc
  let B : ℝ := max (C : ℝ) 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨B,hB,?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq k j d hn hk root ord a ha
  let s := uvOrderedConnectedDiagrams (2 * j + d) j root.1
  let F (i : UVOrderedDiagramIndex (2 * j + d) k j) : (Fin (k * 2 - 1) → PAMTorus L) → ℂ :=
    uvArityOrderedPhysicalDiagram4 u m δ φ root ord i.1.1 i.2.2.1
  let w := uvExteriorWeight P (n := k * 2 - 1) (L := L)
  have hTerms (i : UVOrderedDiagramIndex (2 * j + d) k j) (hi : i ∈ s) :
      Integrable (F i) ∧ Integrable (fun ζ => w ζ * ‖F i ζ‖) ∧
      uvWeightedL1 volume w (F i) ≤ B ^ (2 * j + d + k + j) := by
    letI := uvInsertionOrder i.1.1
    have hConn : ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst i.2.2.1) root.1 v :=
      (mem_filter.mp hi).2
    have hEdges :
        @diagramWickProjectedEdges (UVChainInsertion i.1.1) (Fin k) (Classical.decEq _)
          Sigma.fst i.2.2.1 =
        @diagramWickProjectedEdges (UVChainInsertion i.1.1) (Fin k) (instDecidableEqFin k)
          Sigma.fst i.2.2.1 := by
      ext e
      simp only [diagramWickProjectedEdges, List.mem_toFinset]
    have hConn' : ∀ v, UVReach
        (@diagramWickProjectedEdges (UVChainInsertion i.1.1) (Fin k) (Classical.decEq _)
          Sigma.fst i.2.2.1) root.1 v := by
      rw [hEdges]
      exact hConn
    have hPhysical := @hBound L hL u m δ hL₁ hu hku hm hδ hδ₁ (Fin k) _
      (Classical.decEq _) i.1.1 (uvInsertionOrder i.1.1) (Sum.inr root) i.2.1.1 i.2.2.1 i.2.2.2 hConn' 0
    have hp := diagramWickMatchingLists_length i.2.2.2
    have hs := (mem_powersetCard.mp i.2.1.2).2
    have hLen : i.2.2.1.length = j := by omega
    rw [uvOrderedChainLengths_insertion_card, Fintype.card_fin, hLen] at hPhysical
    have hFinite := hPhysical.trans_lt ENNReal.coe_lt_top
    have H := uvOrderedPhysicalDiagram_term_bound P
      (physicalUVDiagramKernel4_measurable hL₁ hu (hκ.trans_le hku) m δ hφ hc)
      root ord i.1.1 i.2.2.1 hFinite
    refine ⟨H.1,H.2.1,H.2.2.trans ?_⟩
    have hCast := ENNReal.toReal_le_coe_of_le_coe hPhysical
    rw [NNReal.coe_pow] at hCast
    exact hCast.trans (pow_le_pow_left₀ C.coe_nonneg (le_max_left _ _) _)
  have hW : ∀ ζ, 0 ≤ w ζ := fun ζ => zero_le_one.trans (uvExteriorWeight_one_le P ζ)
  have hSum := uvWeightedL1_sum_mul_le s w (uvExteriorWeight_continuous P L).measurable hW a F
    (fun i hi => (hTerms i hi).1) (fun i hi => (hTerms i hi).2.1)
  refine ⟨hSum.1,hSum.2.1,hSum.2.2.trans (uvOrderedDiagramClass_bound hB hh hq hn hk s _ (fun i hi => ?_))⟩
  calc
    ‖a i‖ * uvWeightedL1 volume w (F i) ≤ ‖a i‖ * B ^ (2 * j + d + k + j) :=
      mul_le_mul_of_nonneg_left (hTerms i hi).2.2 (norm_nonneg _)
    _ ≤ (h ^ j * q ^ d) * B ^ (2 * j + d + k + j) :=
      mul_le_mul_of_nonneg_right (ha i hi) (pow_nonneg (zero_le_one.trans hB) _)
    _ = _ := by ring

theorem uvArityOrderedDiagramClass_weighted_le (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {k j d : ℕ}, 0 < 2 * j + d → 0 < k →
      ∀ (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
        (a : UVOrderedDiagramIndex (2 * j + d) k j → ℂ),
        (∀ i ∈ uvOrderedConnectedDiagrams (2 * j + d) j root.1, ‖a i‖ ≤ h ^ j * q ^ d) →
        uvWeightedL1 volume (uvExteriorWeight P)
          (fun ζ : Fin (k * 2 - 1) → PAMTorus L =>
            ∑ i ∈ uvOrderedConnectedDiagrams (2 * j + d) j root.1,
              a i * uvArityOrderedPhysicalDiagram4 u m δ φ root ord i.1.1 i.2.2.1 ζ) ≤
          uvDiagramMajorant (4 * B ^ 2) h q k j d := by
  obtain ⟨B,hB,h⟩ := uvArityOrderedDiagramClass_integrable_weighted_le P hκ hφ hc
  refine ⟨B,hB,?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h₁ q hh hq k j d hn hk root ord a ha
  exact (h hL₁ hu hku hm hδ hδ₁ hh hq hn hk root ord a ha).2.2

end PAM4D
