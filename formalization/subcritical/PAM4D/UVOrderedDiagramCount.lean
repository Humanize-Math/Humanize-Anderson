import PAM4D.UVCommonDegree
import PAM4D.UVWordReindex

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

noncomputable section

namespace PAM4D

instance uvOrderedChainLengthsFintype (n k : ℕ) : Fintype (UVOrderedChainLengths n k) :=
  Fintype.ofEquiv (UVChainCompositions n k) (uvOrderedChainLengths_equiv_compositions n k).symm

abbrev UVOrderedGaussianWords {n k : ℕ} (a : UVOrderedChainLengths n k) (j : ℕ) :=
  ↥((univ : Finset (UVChainInsertion a.1)).powersetCard (2 * j))

abbrev UVOrderedDiagramIndex (n k j : ℕ) :=
  Σ a : UVOrderedChainLengths n k, Σ s : UVOrderedGaussianWords a j,
    letI := uvInsertionOrder a.1
    ↥(diagramWickMatchingLists s.1)

/-- The insertion cardinality in the original slot labeling. -/
theorem uvOrderedChainLengths_insertion_card {n k : ℕ} (a : UVOrderedChainLengths n k) :
    Fintype.card (UVChainInsertion a.1) = n := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using a.2

/-- Exact count at fixed total insertions and pairings without changing slot labels. -/
theorem uvOrderedDiagramIndex_card {n k j : ℕ} (hn : 0 < n) (hk : 0 < k) :
    Fintype.card (UVOrderedDiagramIndex n k j) = (n - 1).choose (k - 1) * n.choose (2 * j) * uvPairingCount j := by
  have hLengths := (Fintype.card_congr (uvOrderedChainLengths_equiv_compositions n k)).trans
    (uvChainCompositions_card hn hk)
  have hWord (a : UVOrderedChainLengths n k) :
      Fintype.card (UVOrderedGaussianWords a j) = n.choose (2 * j) := by
    rw [Fintype.card_coe, card_powersetCard, card_univ, uvOrderedChainLengths_insertion_card]
  have hPair (a : UVOrderedChainLengths n k) (s : UVOrderedGaussianWords a j) :
      letI := uvInsertionOrder a.1
      Fintype.card ↥(diagramWickMatchingLists s.1) = uvPairingCount j := by
    letI := uvInsertionOrder a.1
    rw [Fintype.card_coe]
    exact diagramWickMatchingLists_card_even s.1 j (mem_powersetCard.mp s.2).2
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma, hPair, sum_const, card_univ, hWord, hLengths, nsmul_eq_mul, Nat.cast_id,
    Nat.mul_assoc]

/-- The connected subcollection leaves the same endpoints in place across chain lengths. -/
def uvOrderedConnectedDiagrams (n j : ℕ) {k : ℕ} (root : Fin k) : Finset (UVOrderedDiagramIndex n k j) :=
  univ.filter (fun i => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst i.2.2.1) root v)

theorem uvOrderedConnectedDiagrams_min_pairings {n k j : ℕ} {root : Fin k}
    {i : UVOrderedDiagramIndex n k j} (hi : i ∈ uvOrderedConnectedDiagrams n j root) :
    k - 1 ≤ j := by
  letI := uvInsertionOrder i.1.1
  have hConn := (mem_filter.mp hi).2
  have hMin := diagramConnectedWickMatching_minimum root Sigma.fst i.2.2.2 hConn
  have hWords := (mem_powersetCard.mp i.2.1.2).2
  rw [Fintype.card_fin] at hMin
  omega

theorem uvOrderedDiagramClass_bound {B h q : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h) (hq : 0 ≤ q)
    {k j d : ℕ} (hn : 0 < 2 * j + d) (hk : 0 < k) (s : Finset (UVOrderedDiagramIndex (2 * j + d) k j))
    (weight : UVOrderedDiagramIndex (2 * j + d) k j → ℝ)
    (hWeight : ∀ i ∈ s, weight i ≤ B ^ (2 * j + d + k + j) * h ^ j * q ^ d) :
    (∑ i ∈ s, weight i) ≤ uvDiagramMajorant (4 * B ^ 2) h q k j d := by
  let e : UVOrderedDiagramIndex (2 * j + d) k j ≃ UVDiagramIndex (2 * j + d) k j :=
    Fintype.equivOfCardEq ((uvOrderedDiagramIndex_card hn hk).trans (uvDiagramIndex_card _ _ _).symm)
  have hMapped := uvDiagramClass_bound hB hh hq (s.map e.toEmbedding) (weight ∘ e.symm)
    (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      simpa using hWeight i hi)
  simpa only [sum_map, Function.comp_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hMapped

end PAM4D
