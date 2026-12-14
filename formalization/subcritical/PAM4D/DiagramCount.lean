import PAM4D.PhysicalDiagram
import Mathlib.Combinatorics.Enumerative.Composition

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM4D

private def uvInteriorCut (n : ℕ) : Fin (n - 1) ↪ Fin (n + 1) where
  toFun i := ⟨i.val + 1, by have := i.isLt; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private theorem uvComposition_boundaries (c : CompositionAsSet n) :
    c.boundaries = insert 0 (insert (Fin.last n) ((compositionAsSetEquiv n c).map (uvInteriorCut n))) := by
  let e := compositionAsSetEquiv n
  have hi := congrArg CompositionAsSet.boundaries (e.symm_apply_apply c)
  rw [← hi]
  ext i
  change (i ∈ { j : Fin (n + 1) |
    j = 0 ∨ j = Fin.last n ∨ ∃ (l : Fin (n - 1)) (_hl : l ∈ e c), (j : ℕ) = l + 1 }.toFinset) ↔ _
  simp only [Set.mem_toFinset, Set.mem_setOf_eq, exists_prop, mem_insert, mem_map]
  congr! 2
  constructor
  · rintro ⟨j, hj, hij⟩
    exact ⟨j, hj, Fin.ext hij.symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

private theorem uvComposition_cuts_card {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (compositionAsSetEquiv n (compositionEquiv n c)).card = c.length - 1 := by
  let a := compositionEquiv n c
  let s := (compositionAsSetEquiv n a).map (uvInteriorCut n)
  have h0 : (0 : Fin (n + 1)) ∉ insert (Fin.last n) s := by
    rw [mem_insert]
    rintro (hz | hz)
    · have h := congrArg Fin.val hz
      simp at h
      omega
    · obtain ⟨j, _, hj⟩ := mem_map.mp hz
      have h := congrArg Fin.val hj
      change (j : ℕ) + 1 = 0 at h
      omega
  have hLast : Fin.last n ∉ s := by
    rintro hz
    obtain ⟨j, _, hj⟩ := mem_map.mp hz
    have h := congrArg Fin.val hj
    change (j : ℕ) + 1 = n at h
    have := j.isLt
    omega
  have h := a.card_boundaries_eq_succ_length
  rw [uvComposition_boundaries a, card_insert_of_not_mem h0, card_insert_of_not_mem hLast,
    show s.card = (compositionAsSetEquiv n a).card from card_map (uvInteriorCut n)] at h
  change _ = c.toCompositionAsSet.length + 1 at h
  rw [Composition.toCompositionAsSet_length] at h
  change (compositionAsSetEquiv n a).card = _
  omega

abbrev UVChainCompositions (n k : ℕ) := { c : Composition n // c.length = k }

theorem uvChainCompositions_card {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    Fintype.card (UVChainCompositions n k) = (n - 1).choose (k - 1) := by
  classical
  let e := (compositionEquiv n).trans (compositionAsSetEquiv n)
  have h (c : Composition n) : c.length = k ↔
      e c ∈ (univ : Finset (Fin (n - 1))).powersetCard (k - 1) := by
    have hc : 0 < c.length := List.length_pos_of_sum_pos _ (by rw [c.blocks_sum]; exact hn)
    simp only [mem_powersetCard, subset_univ, true_and, e, Equiv.trans_apply, uvComposition_cuts_card hn]
    omega
  exact (Fintype.card_congr (e.subtypeEquiv h)).trans (by
    simp [Fintype.card_coe, Finset.card_powersetCard])

/-- Number of propagators in each positive-length composition block. -/
def uvCompositionChainLength (c : Composition n) (i : Fin c.length) : ℕ := c.blocksFun i - 1

def uvCompositionInsertionEquiv (c : Composition n) :
    UVChainInsertion (uvCompositionChainLength c) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i => finCongr (Nat.sub_add_cancel (c.one_le_blocksFun i))).trans
    c.blocksFinEquiv

instance uvCompositionInsertionOrder (c : Composition n) :
    LinearOrder (UVChainInsertion (uvCompositionChainLength c)) :=
  LinearOrder.lift' (uvCompositionInsertionEquiv c) (uvCompositionInsertionEquiv c).injective

theorem uvCompositionInsertion_card (c : Composition n) :
    Fintype.card (UVChainInsertion (uvCompositionChainLength c)) = n := by
  rw [Fintype.card_congr (uvCompositionInsertionEquiv c), Fintype.card_fin]

abbrev UVGaussianWords (c : Composition n) (j : ℕ) :=
  ↥((univ : Finset (UVChainInsertion (uvCompositionChainLength c))).powersetCard (2 * j))

/-- Actual diagrams indexed by the chain composition, Gaussian insertion positions, and pairing. -/
abbrev UVActualDiagramIndex (n k j : ℕ) :=
  Σ c : UVChainCompositions n k, Σ s : UVGaussianWords c.1 j, ↥(diagramWickMatchingLists s.1)

theorem uvActualDiagramIndex_card {n k j : ℕ} (hn : 0 < n) (hk : 0 < k) :
    Fintype.card (UVActualDiagramIndex n k j) = (n - 1).choose (k - 1) * n.choose (2 * j) * uvPairingCount j := by
  have hMatch (c : UVChainCompositions n k) (s : UVGaussianWords c.1 j) :
      Fintype.card ↥(diagramWickMatchingLists s.1) = uvPairingCount j := by
    rw [Fintype.card_coe]
    exact diagramWickMatchingLists_card_even s.1 j (mem_powersetCard.mp s.2).2
  have hWords (c : UVChainCompositions n k) : Fintype.card (UVGaussianWords c.1 j) = n.choose (2 * j) := by
    rw [Fintype.card_coe, card_powersetCard, card_univ, uvCompositionInsertion_card]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma, hMatch, sum_const, card_univ, hWords,
    uvChainCompositions_card hn hk, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]

/-- The fixed-count estimate for the actual collection of chain words and Wick matchings. -/
theorem uvActualDiagramClass_bound {B h q : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h) (hq : 0 ≤ q)
    {k j d : ℕ} (hn : 0 < 2 * j + d) (hk : 0 < k)
    (diagrams : Finset (UVActualDiagramIndex (2 * j + d) k j))
    (weight : UVActualDiagramIndex (2 * j + d) k j → ℝ)
    (hWeight : ∀ i ∈ diagrams, weight i ≤ B ^ ((2 * j + d) + k + j) * h ^ j * q ^ d) :
    (∑ i ∈ diagrams, weight i) ≤ uvDiagramMajorant (4 * B ^ 2) h q k j d := by
  classical
  let e : UVActualDiagramIndex (2 * j + d) k j ≃ UVDiagramIndex (2 * j + d) k j :=
    Fintype.equivOfCardEq ((uvActualDiagramIndex_card hn hk).trans (uvDiagramIndex_card _ _ _).symm)
  have hMapped := uvDiagramClass_bound hB hh hq (diagrams.map e.toEmbedding) (weight ∘ e.symm)
    (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      simpa using hWeight i hi)
  simpa only [sum_map, Function.comp_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hMapped

def uvActualDiagramRoot {n k j : ℕ} (hk : 0 < k) (i : UVActualDiagramIndex n k j) :
    UVChainVertex (uvCompositionChainLength i.1.1) :=
  Sum.inr (⟨0, i.1.2.symm ▸ hk⟩, false)

/-- Restrict to pairings that connect all chains, keeping the exterior anchor fixed. -/
def uvActualConnectedDiagrams (n : ℕ) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    Finset (UVActualDiagramIndex n k j) := by
  classical
  exact univ.filter (fun i => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst i.2.2.1)
    (uvChainSlot (uvCompositionChainLength i.1.1) (uvActualDiagramRoot hk i)) v)

theorem uvActualConnectedDiagrams_min_pairings {n k j : ℕ} {hk : 0 < k}
    {i : UVActualDiagramIndex n k j} (hi : i ∈ uvActualConnectedDiagrams n hk j) : k - 1 ≤ j := by
  classical
  have hConn := (mem_filter.mp hi).2
  have hMin := diagramConnectedWickMatching_minimum (uvChainSlot (uvCompositionChainLength i.1.1)
    (uvActualDiagramRoot hk i)) Sigma.fst i.2.2.2 hConn
  rw [Fintype.card_fin] at hMin
  have hWords := (mem_powersetCard.mp i.2.1.2).2
  have hK := i.1.2
  omega

theorem uvActualConnectedDiagrams_eq_empty {n k j : ℕ} (hk : 0 < k) (hj : j < k - 1) :
    uvActualConnectedDiagrams n hk j = ∅ :=
  eq_empty_iff_forall_not_mem.mpr fun _ hi => not_lt_of_ge (uvActualConnectedDiagrams_min_pairings hi) hj

def uvActualPhysicalDiagramMass (P : ℕ) (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) {n k j : ℕ} (hk : 0 < k) (i : UVActualDiagramIndex n k j)
    (x : PAMTorus L) : ℝ≥0∞ :=
  let ℓ := uvCompositionChainLength i.1.1
  uvFullDiagramMass volume (P : ℝ) (uvActualDiagramRoot hk i) (uvChainMandatoryEdges ℓ)
    (uvChainCovarianceEdges ℓ i.2.2.1) (uvChainEdgeKind ℓ) (physicalUVDiagramKernel4 L u m δ φ) x

/-- Sum of the physical weighted spatial masses at fixed counts, over the actual connected diagrams. -/
theorem uvActualPhysicalDiagramClass_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {k j d : ℕ}, 0 < 2 * j + d → ∀ hk : 0 < k,
      ∀ x : PAMTorus L, (∑ i ∈ uvActualConnectedDiagrams (2 * j + d) hk j,
        (uvActualPhysicalDiagramMass P L u m δ φ hk i x).toReal * h ^ j * q ^ d) ≤
          uvDiagramMajorant (4 * B ^ 2) h q k j d := by
  classical
  obtain ⟨C, hBound⟩ := physicalUnitChainWickDiagram_bound P hκ hφ hc
  let B : ℝ := max (C : ℝ) 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨B, hB, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq k j d hn hk x
  apply uvActualDiagramClass_bound hB hh hq hn hk
  intro i hi
  let ℓ := uvCompositionChainLength i.1.1
  have hConn := (mem_filter.mp hi).2
  have hDiagram := hBound hL₁ hu hku hm hδ hδ₁ ℓ (uvActualDiagramRoot hk i) i.2.2.2 hConn x
  have hLength : i.2.2.1.length = j := by
    have h₁ := diagramWickMatchingLists_length i.2.2.2
    have h₂ := (mem_powersetCard.mp i.2.1.2).2
    omega
  have hExp : Fintype.card (UVChainInsertion ℓ) + Fintype.card (Fin i.1.1.length) + i.2.2.1.length =
      2 * j + d + k + j := by
    rw [uvCompositionInsertion_card, Fintype.card_fin, hLength]
    exact congrArg (fun a => 2 * j + d + a + j) i.1.2
  have hCast := ENNReal.toReal_le_coe_of_le_coe hDiagram
  rw [NNReal.coe_pow, hExp] at hCast
  have hPow : (C : ℝ) ^ (2 * j + d + k + j) ≤ B ^ (2 * j + d + k + j) :=
    pow_le_pow_left₀ C.coe_nonneg (le_max_left _ _) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hCast.trans hPow) (pow_nonneg hh j)) (pow_nonneg hq d)

/-- Sum of the physical connected diagrams over the two insertion counts used
    in the ultraviolet higher-cumulant estimate. -/
theorem uvActualPhysicalHigherEntry_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {M k N E : ℕ} (hk : 2 ≤ k),
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 → 2 * (k - 1 + N) ≤ M →
      ∀ x : PAMTorus L, (∑ j ∈ range (N + 1), ∑ d ∈ range (E + 1),
        ∑ i ∈ uvActualConnectedDiagrams (2 * (k - 1 + j) + d) (by omega : 0 < k) (k - 1 + j),
          (uvActualPhysicalDiagramMass P L u m δ φ (by omega : 0 < k) i x).toReal *
            h ^ (k - 1 + j) * q ^ d) ≤ (8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1) := by
  obtain ⟨B, hB, hClass⟩ := uvActualPhysicalDiagramClass_bound P hκ hφ hc
  let C := 4 * B ^ 2
  have hC : 1 ≤ C := le_trans (by norm_num : (1 : ℝ) ≤ 4) (by
    simpa [C] using mul_le_mul_of_nonneg_left (one_le_pow₀ hB (n := 2)) (by norm_num : (0 : ℝ) ≤ 4))
  refine ⟨C, hC, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq M k N E hk hGaussian hBare hCut x
  calc
    _ ≤ ∑ j ∈ range (N + 1), ∑ d ∈ range (E + 1), uvDiagramMajorant C h q k (k - 1 + j) d := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro d _
      exact hClass hL₁ hu hku hm hδ hδ₁ hh hq (by omega) (by omega) x
    _ ≤ _ := uvHigher_entry_bound hC hh hq hk hGaussian hBare hCut

/-- Physical connected diagram masses at the polynomial cutoff. The Gaussian
    index starts at the minimum for connectedness. Each deterministic vertex
    consumes at least two degrees. -/
def uvActualPhysicalCutoffMass (P : ℕ) (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) (h q : ℝ) (M : ℕ) {k : ℕ} (hk : 0 < k) (x : PAMTorus L) : ℝ :=
  ∑ j ∈ (range (M / 2 - (k - 1) + 1)).filter (fun j => 2 * (k - 1 + j) ≤ M),
    ∑ d ∈ (range (M / 2 + 1)).filter (fun d => 2 * (k - 1 + j) + 2 * d ≤ M),
      ∑ i ∈ uvActualConnectedDiagrams (2 * (k - 1 + j) + d) hk (k - 1 + j),
        (uvActualPhysicalDiagramMass P L u m δ φ hk i x).toReal * h ^ (k - 1 + j) * q ^ d

theorem uvActualPhysicalCutoffMass_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {M k : ℕ} (hk : 2 ≤ k),
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
      ∀ x : PAMTorus L, uvActualPhysicalCutoffMass P L u m δ φ h q M (by omega : 0 < k) x ≤
        (8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1) := by
  obtain ⟨C, hC, hHigher⟩ := uvActualPhysicalHigherEntry_bound P hκ hφ hc
  refine ⟨C, hC, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq M k hk hGaussian hBare x
  by_cases hCut : 2 * (k - 1) ≤ M
  · have hCut' : 2 * (k - 1 + (M / 2 - (k - 1))) ≤ M := by omega
    refine le_trans ?_ (hHigher hL₁ hu hku hm hδ hδ₁ hh hq (N := M / 2 - (k - 1))
      (E := M / 2) hk hGaussian hBare hCut' x)
    unfold uvActualPhysicalCutoffMass
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => ?_)).trans ?_
    · exact sum_nonneg fun d _ => sum_nonneg fun i _ => by positivity
    · apply sum_le_sum
      intro j _
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun d _ _ => sum_nonneg fun i _ => by positivity)
  · have hEmpty : ((range (M / 2 - (k - 1) + 1)).filter (fun j => 2 * (k - 1 + j) ≤ M)) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro j hj
      have := (mem_filter.mp hj).2
      omega
    unfold uvActualPhysicalCutoffMass
    rw [hEmpty, sum_empty]
    positivity

end PAM4D
