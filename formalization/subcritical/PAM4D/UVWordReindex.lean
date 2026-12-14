import PAM4D.UVWordCoefficients

open Finset
open scoped BigOperators

namespace PAM4D

/-- One nonnegative propagator length per slot, with the corresponding
    positive insertion lengths summing to `n`. -/
abbrev UVOrderedChainLengths (n k : ℕ) := {ℓ : Fin k → ℕ // (∑ i, (ℓ i + 1)) = n}

private def uvChainComposition_ofLengths {n k : ℕ} (a : UVOrderedChainLengths n k) :
    UVChainCompositions n k := by
  refine ⟨⟨List.ofFn (fun i => a.1 i + 1), ?_, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    omega
  · rw [List.sum_ofFn]
    exact a.2
  · exact List.length_ofFn

private def uvChainLengths_ofComposition {n k : ℕ} (c : UVChainCompositions n k) :
    UVOrderedChainLengths n k := by
  refine ⟨fun i => c.1.blocksFun (Fin.cast c.2.symm i) - 1, ?_⟩
  have h (i : Fin k) : c.1.blocksFun (Fin.cast c.2.symm i) - 1 + 1 = c.1.blocksFun (Fin.cast c.2.symm i) :=
    Nat.sub_add_cancel (c.1.one_le_blocksFun _)
  simp_rw [h]
  exact (Fintype.sum_equiv (finCongr c.2.symm) _ c.1.blocksFun (fun _ => rfl)).trans c.1.sum_blocksFun

/-- Ordered chain lengths and the positive-block compositions used in the
    fixed-count diagram classes index exactly the same choices. -/
def uvOrderedChainLengths_equiv_compositions (n k : ℕ) : UVOrderedChainLengths n k ≃ UVChainCompositions n k where
  toFun := uvChainComposition_ofLengths
  invFun := uvChainLengths_ofComposition
  left_inv := by
    intro a
    apply Subtype.ext
    funext i
    dsimp [uvChainLengths_ofComposition, uvChainComposition_ofLengths, Composition.blocksFun]
    simp
  right_inv := by
    rintro ⟨c, hc⟩
    subst k
    apply Subtype.ext
    apply Composition.ext
    change List.ofFn (fun i => c.blocksFun (Fin.cast rfl i) - 1 + 1) = c.blocks
    have h (i : Fin c.length) : c.blocksFun (Fin.cast rfl i) - 1 + 1 = c.blocksFun i :=
      Nat.sub_add_cancel (c.one_le_blocksFun i)
    simp_rw [h]
    exact c.ofFn_blocksFun

/-- Choosing the binary insertion word in each chain is equivalent to
    choosing one finite set of Gaussian positions in their disjoint union. -/
def uvSimultaneousWords_equiv_gaussianPositions {K : Type*} [Fintype K] [DecidableEq K]
    (ℓ : K → ℕ) : ((i : K) → Fin (ℓ i + 1) → Bool) ≃ Finset (UVChainInsertion ℓ) where
  toFun w := univ.filter (fun v => w v.1 v.2 = false)
  invFun := uvChainWordOfGaussianPositions ℓ
  left_inv w := by
    funext i z
    cases h : w i z <;> simp [uvChainWordOfGaussianPositions, h]
  right_inv s := by
    ext v
    rcases v with ⟨i, z⟩
    simp [uvChainWordOfGaussianPositions]

def uvOrderedChainLengths_insertionEquiv {n k : ℕ} (a : UVOrderedChainLengths n k) :
    UVChainInsertion a.1 ≃
      UVChainInsertion (uvCompositionChainLength ((uvOrderedChainLengths_equiv_compositions n k) a).1) := by
  let e := uvOrderedChainLengths_equiv_compositions n k
  let c := e a
  have h (i : Fin k) : a.1 i = uvCompositionChainLength c.1 (Fin.cast c.2.symm i) :=
    (congrFun (congrArg Subtype.val (e.left_inv a)) i).symm
  exact Equiv.sigmaCongr (finCongr c.2.symm) fun i => finCongr (congrArg (· + 1) (h i))

/-- Reindex all simultaneous operator-word choices as a composition and
    a finite set of actual Gaussian positions. No counting inequality is used. -/
def uvOrderedChainWords_equiv_compositionPositions (n k : ℕ) :
    (Σ a : UVOrderedChainLengths n k, (i : Fin k) → Fin (a.1 i + 1) → Bool) ≃
      Σ c : UVChainCompositions n k, Finset (UVChainInsertion (uvCompositionChainLength c.1)) :=
  Equiv.sigmaCongr (uvOrderedChainLengths_equiv_compositions n k) fun a =>
    (uvSimultaneousWords_equiv_gaussianPositions a.1).trans (uvOrderedChainLengths_insertionEquiv a).finsetCongr

/-- Once a total degree bound is imposed, each individual chain occurs
    inside the finite Neumann expansion at that cutoff. -/
theorem uvOrderedChainLengths_lt_of_total_le {n k M : ℕ} (a : UVOrderedChainLengths n k)
    (h : n ≤ M) (i : Fin k) : a.1 i < M := by
  have h₁ : a.1 i + 1 ≤ ∑ j : Fin k, (a.1 j + 1) :=
    single_le_sum (f := fun j : Fin k => a.1 j + 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [a.2] at h₁
  omega

end PAM4D
