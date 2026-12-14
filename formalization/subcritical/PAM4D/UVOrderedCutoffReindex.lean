import PAM4D.UVOrderedDiagramCount

open Finset
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

set_option maxHeartbeats 60000

abbrev UVBoundedWordLengths (N k : ℕ) := {ℓ : Fin k → ℕ // ∀ v, ℓ v ≤ N}

def uvBoundedWordLengthsEquiv (N k : ℕ) : (Fin k → Fin (N + 1)) ≃ UVBoundedWordLengths N k where
  toFun j := ⟨fun v => (j v).val, fun v => Nat.le_of_lt_succ (j v).isLt⟩
  invFun a v := ⟨a.1 v, Nat.lt_succ_of_le (a.2 v)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance uvBoundedWordLengthsFintype (N k : ℕ) : Fintype (UVBoundedWordLengths N k) :=
  Fintype.ofEquiv _ (uvBoundedWordLengthsEquiv N k)

abbrev UVOrderedRawDiagram (N k : ℕ) :=
  Σ a : UVBoundedWordLengths N k, Σ s : Finset (UVChainInsertion a.1),
    letI := uvInsertionOrder a.1
    ↥(diagramWickMatchingLists s)

def uvOrderedRawBareCount {N k : ℕ} (a : UVOrderedRawDiagram N k) : ℕ :=
  (∑ v, (a.1.1 v + 1)) - 2 * a.2.2.1.length

abbrev UVOrderedRawCutoffDiagram (N k : ℕ) :=
  {a : UVOrderedRawDiagram N k // 2 * a.2.2.1.length + 2 * uvOrderedRawBareCount a ≤ N}

abbrev UVOrderedGroupedCutoffDiagram (N k : ℕ) :=
  {a : Σ j : Fin (N + 1), Σ d : Fin (N + 1), UVOrderedDiagramIndex (2 * j.val + d.val) k j.val //
    2 * a.1.val + 2 * a.2.1.val ≤ N}

private theorem uvOrderedGroupedCutoffDiagram_ext {N k : ℕ} (x y : UVOrderedGroupedCutoffDiagram N k)
    (hJ : x.1.1.val = y.1.1.val) (hD : x.1.2.1.val = y.1.2.1.val)
    (hLen : x.1.2.2.1.1 = y.1.2.2.1.1)
    (hSelected : HEq x.1.2.2.2.1.1 y.1.2.2.2.1.1)
    (hPairs : HEq x.1.2.2.2.2.1 y.1.2.2.2.2.1) : x = y := by
  rcases x with ⟨⟨j, d, ℓ, s, p⟩, hx⟩
  rcases y with ⟨⟨j', d', ℓ', s', p'⟩, hy⟩
  have hj : j = j' := Fin.ext hJ
  subst j'
  have hd : d = d' := Fin.ext hD
  subst d'
  have hl : ℓ = ℓ' := Subtype.ext hLen
  subst ℓ'
  have hs : s = s' := Subtype.ext (eq_of_heq hSelected)
  subst s'
  have hp : p = p' := Subtype.ext (eq_of_heq hPairs)
  subst p'
  rfl

private theorem uvRawDiagram_pair_card_le {N k : ℕ} (a : UVOrderedRawDiagram N k) :
    2 * a.2.2.1.length ≤ Fintype.card (UVChainInsertion a.1.1) := by
  letI := uvInsertionOrder a.1.1
  have h := diagramWickMatchingLists_length a.2.2.2
  exact h.le.trans (card_le_univ a.2.1)

private theorem uvRawDiagram_insertions {N k : ℕ} (a : UVOrderedRawDiagram N k) :
    (∑ v, (a.1.1 v + 1)) = Fintype.card (UVChainInsertion a.1.1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

private theorem uvCutoff_left_lt {N j d : ℕ} (h : 2 * j + 2 * d ≤ N) : j < N + 1 := by omega

private theorem uvCutoff_right_lt {N j d : ℕ} (h : 2 * j + 2 * d ≤ N) : d < N + 1 := by omega

private theorem uvCutoff_total_le {N j d : ℕ} (h : 2 * j + 2 * d ≤ N) : 2 * j + d ≤ N := by omega

private theorem uvPairLength_eq {j p s : ℕ} (hp : 2 * p = s) (hs : s = 2 * j) : p = j := by omega

private def uvOrderedGrouped_ofData {N k : ℕ} (ℓ : Fin k → ℕ)
    (s : Finset (UVChainInsertion ℓ)) (p : ↥(@diagramWickMatchingLists _ (uvInsertionOrder ℓ) s))
    (j d : ℕ) (hn : (∑ v, (ℓ v + 1)) = 2 * j + d) (hs : s.card = 2 * j)
    (hCut : 2 * j + 2 * d ≤ N) : UVOrderedGroupedCutoffDiagram N k := by
  let A : UVOrderedChainLengths (2 * j + d) k := ⟨ℓ,hn⟩
  let S : UVOrderedGaussianWords A j := ⟨s, mem_powersetCard.mpr ⟨subset_univ s, hs⟩⟩
  let jf : Fin (N + 1) := ⟨j, uvCutoff_left_lt hCut⟩
  let df : Fin (N + 1) := ⟨d, uvCutoff_right_lt hCut⟩
  refine ⟨⟨jf,df,?_⟩,hCut⟩
  change UVOrderedDiagramIndex (2 * j + d) k j
  refine ⟨A,S,?_⟩
  change ↥(@diagramWickMatchingLists _ (uvInsertionOrder ℓ) s)
  exact p

private def uvOrderedCutoff_group {N k : ℕ} (a : UVOrderedRawCutoffDiagram N k) :
    UVOrderedGroupedCutoffDiagram N k := by
  let ℓ := a.1.1.1
  let s := a.1.2.1
  let p := a.1.2.2
  let j := p.1.length
  let d := uvOrderedRawBareCount a.1
  have hPairCount : 2 * j = s.card := by
    letI := uvInsertionOrder ℓ
    exact diagramWickMatchingLists_length p.2
  have hCut : 2 * j + 2 * d ≤ N := a.2
  have hCard : 2 * j ≤ ∑ v, (ℓ v + 1) :=
    (uvRawDiagram_pair_card_le a.1).trans_eq (uvRawDiagram_insertions a.1).symm
  have hn : (∑ v, (ℓ v + 1)) = 2 * j + d :=
    (Nat.add_sub_of_le hCard).symm
  exact uvOrderedGrouped_ofData ℓ s p j d hn hPairCount.symm hCut

private def uvOrderedRaw_ofData {N k : ℕ} (ℓ : Fin k → ℕ)
    (s : Finset (UVChainInsertion ℓ)) (p : ↥(@diagramWickMatchingLists _ (uvInsertionOrder ℓ) s))
    (hℓ : ∀ v, ℓ v ≤ N)
    (hCut : 2 * p.1.length + 2 * ((∑ v, (ℓ v + 1)) - 2 * p.1.length) ≤ N) :
    UVOrderedRawCutoffDiagram N k := by
  let A : UVBoundedWordLengths N k := ⟨ℓ,hℓ⟩
  let I : UVOrderedRawDiagram N k := by
    refine ⟨A,s,?_⟩
    change ↥(@diagramWickMatchingLists _ (uvInsertionOrder ℓ) s)
    exact p
  exact ⟨I,hCut⟩

private def uvOrderedCutoff_ungroup {N k : ℕ} (a : UVOrderedGroupedCutoffDiagram N k) :
    UVOrderedRawCutoffDiagram N k := by
  let j := a.1.1.val
  let d := a.1.2.1.val
  let i := a.1.2.2
  let ℓ := i.1.1
  let s := i.2.1.1
  let p := i.2.2
  have hCut : 2 * j + 2 * d ≤ N := a.2
  have hLen : p.1.length = j := by
    have hs := (mem_powersetCard.mp i.2.1.2).2
    change s.card = 2 * j at hs
    letI := uvInsertionOrder ℓ
    have hp := diagramWickMatchingLists_length p.2
    exact uvPairLength_eq hp hs
  have hℓ (v : Fin k) : ℓ v ≤ N := by
    have hv : ℓ v + 1 ≤ ∑ t, (ℓ t + 1) :=
      single_le_sum (f := fun t => ℓ t + 1) (fun _ _ => Nat.zero_le _) (mem_univ v)
    change ℓ v + 1 ≤ ∑ t, (i.1.1 t + 1) at hv
    rw [i.1.2] at hv
    change ℓ v + 1 ≤ 2 * j + d at hv
    exact (Nat.le_succ _).trans (hv.trans (uvCutoff_total_le hCut))
  have hCut' : 2 * p.1.length + 2 * ((∑ v, (i.1.1 v + 1)) - 2 * p.1.length) ≤ N := by
    rw [hLen, i.1.2]
    change 2 * j + 2 * ((2 * j + d) - 2 * j) ≤ N
    simpa only [Nat.add_sub_cancel_left] using hCut
  exact uvOrderedRaw_ofData ℓ s p hℓ hCut'

/-- Exact grouping by the number of Wick pairs and the number of bare
    insertions. The maps preserve chain lengths, selected positions and
    individual pairing lists. -/
def uvOrderedCutoffDiagramEquiv (N k : ℕ) :
    UVOrderedRawCutoffDiagram N k ≃ UVOrderedGroupedCutoffDiagram N k where
  toFun := uvOrderedCutoff_group
  invFun := uvOrderedCutoff_ungroup
  left_inv := by
    rintro ⟨⟨⟨ℓ,hℓ⟩, s, p⟩, h⟩
    rfl
  right_inv := by
    intro a
    apply uvOrderedGroupedCutoffDiagram_ext
    · change a.1.2.2.2.2.1.length = a.1.1.val
      have hs := (mem_powersetCard.mp a.1.2.2.2.1.2).2
      letI := uvInsertionOrder a.1.2.2.1.1
      have h := diagramWickMatchingLists_length a.1.2.2.2.2.2
      exact uvPairLength_eq h hs
    · change (∑ v, (a.1.2.2.1.1 v + 1)) - 2 * a.1.2.2.2.2.1.length = a.1.2.1.val
      rw [a.1.2.2.1.2]
      have hs := (mem_powersetCard.mp a.1.2.2.2.1.2).2
      letI := uvInsertionOrder a.1.2.2.1.1
      have h := diagramWickMatchingLists_length a.1.2.2.2.2.2
      rw [uvPairLength_eq h hs, Nat.add_sub_cancel_left]
    · rfl
    · rfl
    · rfl

/-- The operator-word form of the same raw diagram, before grouping by counts. -/
abbrev UVOperatorWordWickIndex (N k : ℕ) :=
  Σ a : Fin k → UVWordIndex N,
    let ℓ (v : Fin k) := ((a v).1 : ℕ)
    letI := uvInsertionOrder ℓ
    ↥(diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2)))

def uvOperatorWordsEquiv_boundedLengths (N k : ℕ) :
    (Fin k → UVWordIndex N) ≃
      Σ a : UVBoundedWordLengths N k, ∀ v, Fin (a.1 v + 1) → Bool where
  toFun a := ⟨uvBoundedWordLengthsEquiv N k (fun v => (a v).1), fun v => (a v).2⟩
  invFun a v := ⟨(uvBoundedWordLengthsEquiv N k).symm a.1 v, a.2 v⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def uvOperatorWordsEquiv_selected (N k : ℕ) :
    (Fin k → UVWordIndex N) ≃
      Σ a : UVBoundedWordLengths N k, Finset (UVChainInsertion a.1) :=
  (uvOperatorWordsEquiv_boundedLengths N k).trans
    (Equiv.sigmaCongrRight fun a => uvSimultaneousWords_equiv_gaussianPositions a.1)

/-- Turning selected Gaussian sites into a single set changes no Wick data. -/
def uvOperatorWordWickEquiv_raw (N k : ℕ) : UVOperatorWordWickIndex N k ≃ UVOrderedRawDiagram N k :=
  (Equiv.sigmaCongr (uvOperatorWordsEquiv_selected N k) fun _ => Equiv.refl _).trans
    (Equiv.sigmaAssoc (fun a s => ↥(@diagramWickMatchingLists _ (uvInsertionOrder a.1) s)))

abbrev UVOperatorWordWickCutoffIndex (N k : ℕ) :=
  {a : UVOperatorWordWickIndex N k //
    2 * a.2.1.length + 2 * ((∑ v, ((a.1 v).1.val + 1)) - 2 * a.2.1.length) ≤ N}

/-- The actual operator words with nonzero possible retained degree are
    equivalent to the grouped connected-diagram classes before imposing
    the separate connectivity test. -/
def uvOperatorWordWickEquiv_grouped (N k : ℕ) :
    UVOperatorWordWickCutoffIndex N k ≃ UVOrderedGroupedCutoffDiagram N k :=
  ((uvOperatorWordWickEquiv_raw N k).subtypeEquiv (fun _ => Iff.rfl)).trans (uvOrderedCutoffDiagramEquiv N k)

/-- Sum a diagram observable after grouping by counts without changing its
    chain coordinates or the endpoints of its Wick pairs. -/
theorem uvOperatorWordWick_sum_eq_grouped {E : Type*} [AddCommMonoid E] (N k : ℕ)
    (F : ∀ ℓ : Fin k → ℕ, List (UVChainInsertion ℓ × UVChainInsertion ℓ) → E) :
    (∑ a : UVOperatorWordWickCutoffIndex N k, F (fun v => (a.1.1 v).1) a.1.2.1) =
      ∑ b : UVOrderedGroupedCutoffDiagram N k, F b.1.2.2.1.1 b.1.2.2.2.2.1 :=
  Fintype.sum_equiv (uvOperatorWordWickEquiv_grouped N k) _ _ (fun _ => rfl)

end PAM4D
