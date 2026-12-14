import PAM4D.TaggedStochasticTrajectory

/-!
# Actual tag assignment of two physical stochastic daughter blocks
-/

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V : Type*} [Fintype V]

/-- A connected daughter retains its own insertion degree in the split
slot and the old degrees of the other slots assigned to its block. -/
def taggedDaughterDegrees (n : V → ℕ) (i : V) (d : ℕ) (A : Finset V) (j : V) : ℕ :=
  if j = i then d else if j ∈ A then n j else 0

theorem taggedDaughterDegrees_add (n : V → ℕ) (i : V) {d e : ℕ} (h : d + e = n i) (A : Finset V) :
    taggedDaughterDegrees n i d A + taggedDaughterDegrees n i e (hierarchyRemaining i \ A) = n := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [taggedDaughterDegrees] using h
  · have hJ : j ∈ hierarchyRemaining i := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
    by_cases hA : j ∈ A <;> simp [taggedDaughterDegrees, hj, hA, hJ, Finset.mem_sdiff]

/-- At each physical connector, the tagged product-cumulant rule
multiplies the two genuine retained daughter monomials. Both singleton
cases and all proper binary splits use the same common sample. -/
theorem taggedCumulantConnectorSource_split {S : Type*} [CommRing S] [Algebra ℂ S]
    (M : ℕ) (label : V → Fin 2) (n : V → ℕ) (E : S →ₗ[ℂ] ℂ)
    (Z : V → S) (i : V) (r : {d // d ∈ antidiagonal (n i)}) (x y : S) :
    cumulantConnectorSource E Z i x y • taggedSlotMonomial M label n =
      twoRootCumulant E x y Z (hierarchyRemaining i) • taggedSlotMonomial M label n +
        ∑ A ∈ (hierarchyRemaining i).powerset,
          (oneRootCumulant E x Z A • taggedSlotMonomial M label (taggedDaughterDegrees n i r.1.1 A)) *
            (oneRootCumulant E y Z (hierarchyRemaining i \ A) • taggedSlotMonomial M label
              (taggedDaughterDegrees n i r.1.2 (hierarchyRemaining i \ A))) := by
  have hr : r.1.1 + r.1.2 = n i := Finset.mem_antidiagonal.mp r.2
  rw [cumulantConnectorSource, add_smul, Finset.sum_smul]
  apply congrArg (fun q : TaggedL1Algebra M =>
    (twoRootCumulant E x y Z (hierarchyRemaining i) • taggedSlotMonomial M label n) + q)
  exact Finset.sum_congr rfl fun A _ => by
    rw [smul_mul_smul_comm, taggedSlotMonomial_mul, taggedDaughterDegrees_add n i hr A]

end PAM4D
