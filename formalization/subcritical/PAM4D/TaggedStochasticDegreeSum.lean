import PAM4D.TaggedStochasticDaughters

/-!
# Finite degree counting for the actual tagged binary source
-/

open Finset Function
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V : Type*} [Fintype V]

/-- The physical slot degree together with the degrees of its two
daughters. The antidiagonal is exactly the retained finite source index. -/
abbrev TaggedBinaryDegreeIndex (M : ℕ) (i : V) :=
  Σ n : V → Fin (M + 1), {d // d ∈ antidiagonal (n i : ℕ)}

def taggedBinaryDegreePair (M : ℕ) (i : V) (A : Finset V) (w : TaggedBinaryDegreeIndex M i) :
    ((↥(insert i A) → Fin (M + 1)) × (↥(insert i (hierarchyRemaining i \ A)) → Fin (M + 1))) := by
  have hw : w.2.1.1 + w.2.1.2 = (w.1 i : ℕ) := Finset.mem_antidiagonal.mp w.2.2
  have hm := (w.1 i).isLt
  exact (fun j => if j.1 = i then ⟨w.2.1.1,by omega⟩ else w.1 j.1,
    fun j => if j.1 = i then ⟨w.2.1.2,by omega⟩ else w.1 j.1)

theorem taggedBinaryDegreePair_injective (M : ℕ) (i : V) (A : Finset V) :
    Function.Injective (taggedBinaryDegreePair M i A) := by
  intro w z h
  have hd : w.2.1.1 = z.2.1.1 := by
    have h' := congrArg (fun p => (p.1 ⟨i,mem_insert_self _ _⟩).val) h
    simpa [taggedBinaryDegreePair] using h'
  have he : w.2.1.2 = z.2.1.2 := by
    have h' := congrArg (fun p => (p.2 ⟨i,mem_insert_self _ _⟩).val) h
    simpa [taggedBinaryDegreePair] using h'
  have hn : w.1 = z.1 := by
    funext j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      rw [← Finset.mem_antidiagonal.mp w.2.2, ← Finset.mem_antidiagonal.mp z.2.2, hd, he]
    · by_cases hA : j ∈ A
      · have h' := congrArg (fun p => p.1 ⟨j,mem_insert_of_mem hA⟩) h
        simpa [taggedBinaryDegreePair, hj] using h'
      · have hB : j ∈ hierarchyRemaining i \ A :=
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨hj,mem_univ _⟩,hA⟩
        have h' := congrArg (fun p => p.2 ⟨j,mem_insert_of_mem hB⟩) h
        simpa [taggedBinaryDegreePair, hj] using h'
  cases w with
  | mk nw dw =>
    cases z with
    | mk nz dz =>
      dsimp only at hn
      subst nz
      have hAll : dw = dz := Subtype.ext (Prod.ext hd he)
      subst dz
      rfl

/-- Summing products of daughter norms over actual split degrees costs
only the product of the two finite coefficient sums. The inhomogeneous
cutoff discards some degree pairs, which can only decrease this sum. -/
theorem taggedBinaryDegree_sum_bound (M : ℕ) (i : V) (A : Finset V)
    (F : (↥(insert i A) → Fin (M + 1)) → ℝ)
    (G : (↥(insert i (hierarchyRemaining i \ A)) → Fin (M + 1)) → ℝ)
    (hF : ∀ a, 0 ≤ F a) (hG : ∀ b, 0 ≤ G b) :
    (∑ w : TaggedBinaryDegreeIndex M i, F ((taggedBinaryDegreePair M i A w).1) *
      G ((taggedBinaryDegreePair M i A w).2)) ≤ (∑ a, F a) * (∑ b, G b) := by
  let e := taggedBinaryDegreePair M i A
  let f (z : (↥(insert i A) → Fin (M + 1)) × (↥(insert i (hierarchyRemaining i \ A)) → Fin (M + 1))) :=
    F z.1 * G z.2
  have he := taggedBinaryDegreePair_injective M i A
  have hImage : (∑ z ∈ (Finset.univ : Finset (TaggedBinaryDegreeIndex M i)).image e, f z) =
      ∑ w : TaggedBinaryDegreeIndex M i, f (e w) :=
    Finset.sum_image (fun _ _ _ _ h => he h)
  calc
    _ = ∑ z ∈ (Finset.univ : Finset (TaggedBinaryDegreeIndex M i)).image e, f z := hImage.symm
    _ ≤ ∑ z, f z := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => mul_nonneg (hF z.1) (hG z.2)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      exact sum_congr rfl fun a _ => (Finset.mul_sum _ G (F a)).symm

end PAM4D
