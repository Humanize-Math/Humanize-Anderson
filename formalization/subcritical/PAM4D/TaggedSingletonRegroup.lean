import PAM4D.TaggedProjectedMassSource
import PAM4D.TaggedBinaryMassProduct

/-!
# Regroup the actual projected binary source in retained coefficients
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

omit [Fintype V] [Fact (0 < L)] in
theorem wilsonLeftEndpointFamily_congr_degree4 (X : V → ℕ → T → T → Ω → ℂ)
    (i : V) (A : Finset V) {n n' : V → ℕ} (h : ∀ j ∈ A, n j = n' j) (a : ℕ) :
    wilsonLeftEndpointFamily (P := P) X i n a A = wilsonLeftEndpointFamily (P := P) X i n' a A := by
  unfold wilsonLeftEndpointFamily
  have he : (fun s : Option (WilsonBlockSlot A) => s.elim (X i a) (fun k => X k.1 (n k.1))) =
      fun s => s.elim (X i a) (fun k => X k.1 (n' k.1)) := by
    funext j
    rcases j with (_ | j)
    · rfl
    · exact congrArg (X j.1) (h j.1 j.2)
  rw [he]

omit [Fintype V] [Fact (0 < L)] in
theorem wilsonRightEndpointFamily_congr_degree4 (X : V → ℕ → T → T → Ω → ℂ)
    (i : V) (A : Finset V) {n n' : V → ℕ} (h : ∀ j ∈ A, n j = n' j) (a : ℕ) :
    wilsonRightEndpointFamily (P := P) X i n a A = wilsonRightEndpointFamily (P := P) X i n' a A := by
  unfold wilsonRightEndpointFamily
  have he : (fun s : Option (WilsonBlockSlot A) => s.elim (X i a) (fun k => X k.1 (n k.1))) =
      fun s => s.elim (X i a) (fun k => X k.1 (n' k.1)) := by
    funext j
    rcases j with (_ | j)
    · rfl
    · exact congrArg (X j.1) (h j.1 j.2)
  rw [he]

def taggedLeftDegreeMass4 (X : V → ℕ → T → T → Ω → ℂ) {M : ℕ} (i : V) (A : Finset V)
    (n : ↥(insert i A) → Fin (M+1)) : ℂ :=
  ∫ z : WilsonBlockExterior A → T, wilsonLeftEndpointFamily (P := P) X i (taggedDaughterLift4 n)
    (n ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) A (unoptionEndpoints (z,0))

def taggedRightDegreeMass4 (X : V → ℕ → T → T → Ω → ℂ) {M : ℕ} (i : V) (A : Finset V)
    (n : ↥(insert i A) → Fin (M+1)) : ℂ :=
  ∫ z : WilsonBlockExterior A → T, wilsonRightEndpointFamily (P := P) X i (taggedDaughterLift4 n)
    (n ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) A (unoptionEndpoints (z,0))

def taggedRetainedLeftMass4 (X : V → ℕ → T → T → Ω → ℂ) (M : ℕ) (label : V → Fin 2)
    (i : V) (A : Finset V) : TaggedL1Algebra M :=
  ∑ n : ↥(insert i A) → Fin (M+1), taggedLeftDegreeMass4 (P := P) X i A n •
    taggedSlotMonomial M label (taggedDaughterLift4 n)

def taggedRetainedRightMass4 (X : V → ℕ → T → T → Ω → ℂ) (M : ℕ) (label : V → Fin 2)
    (i : V) (A : Finset V) : TaggedL1Algebra M :=
  ∑ n : ↥(insert i A) → Fin (M+1), taggedRightDegreeMass4 (P := P) X i A n •
    taggedSlotMonomial M label (taggedDaughterLift4 n)

private theorem taggedDaughterMassProduct4_eq_split_degrees (X : V → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (i : V) (A : Finset V) (hA : A ⊆ hierarchyRemaining i) (w : TaggedBinaryDegreeIndex M i) :
    taggedDaughterMassProduct4 (P := P) X (fun j => (w.1 j : ℕ)) i w.2.1.1 w.2.1.2 A =
      taggedLeftDegreeMass4 (P := P) X i A (taggedBinaryDegreePair M i A w).1 *
        taggedRightDegreeMass4 (P := P) X i (hierarchyRemaining i \ A) (taggedBinaryDegreePair M i A w).2 := by
  let e := taggedBinaryDegreePair M i A w
  have hL (j : V) (hj : j ∈ A) : taggedDaughterLift4 e.1 j = (w.1 j : ℕ) := by
    have hne : j ≠ i := (Finset.mem_erase.mp (hA hj)).1
    simp [taggedDaughterLift4,e,taggedBinaryDegreePair,hne,hj]
  have hR (j : V) (hj : j ∈ hierarchyRemaining i \ A) : taggedDaughterLift4 e.2 j = (w.1 j : ℕ) := by
    have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
    have hNo : j ∉ A := (Finset.mem_sdiff.mp hj).2
    have hRest : j ∈ hierarchyRemaining i := (Finset.mem_sdiff.mp hj).1
    simp [taggedDaughterLift4,e,taggedBinaryDegreePair,hne,hNo,hRest,Finset.mem_sdiff]
  have ha : (e.1 ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) = w.2.1.1 := by
    simp [e,taggedBinaryDegreePair]
  have hb : (e.2 ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) = w.2.1.2 := by
    simp [e,taggedBinaryDegreePair]
  unfold taggedDaughterMassProduct4 taggedLeftDegreeMass4 taggedRightDegreeMass4
  change _ = (∫ z, wilsonLeftEndpointFamily (P := P) X i (taggedDaughterLift4 e.1)
    (e.1 ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) A (unoptionEndpoints (z,0))) *
    (∫ z, wilsonRightEndpointFamily (P := P) X i (taggedDaughterLift4 e.2)
    (e.2 ⟨i,Finset.mem_insert_self _ _⟩ : ℕ) (hierarchyRemaining i \ A) (unoptionEndpoints (z,0)))
  rw [ha,hb,wilsonLeftEndpointFamily_congr_degree4 X i A hL,
    wilsonRightEndpointFamily_congr_degree4 X i (hierarchyRemaining i \ A) hR]

/-- The exact projected binary term regroups as the product of the
actual retained mass of its left daughter and that of its right
daughter. This holds for the two covariance singleton orientations. -/
theorem taggedDaughterMassProduct4_sum_eq_retained_mul (X : V → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (label : V → Fin 2) (i : V) (A : Finset V) (hA : A ⊆ hierarchyRemaining i) :
    (∑ n : V → Fin (M+1), ∑ j : {ab // ab ∈ antidiagonal (n i : ℕ)},
      taggedDaughterMassProduct4 (P := P) X (fun k => (n k : ℕ)) i j.1.1 j.1.2 A •
        taggedSlotMonomial M label (fun k => (n k : ℕ))) =
      taggedRetainedLeftMass4 (P := P) X M label i A *
        taggedRetainedRightMass4 (P := P) X M label i (hierarchyRemaining i \ A) := by
  have h := (Fintype.sum_sigma (fun w : TaggedBinaryDegreeIndex M i =>
    taggedDaughterMassProduct4 (P := P) X (fun k => (w.1 k : ℕ)) i w.2.1.1 w.2.1.2 A •
      taggedSlotMonomial M label (fun k => (w.1 k : ℕ)))).symm
  refine h.trans ?_
  simp_rw [taggedDaughterMassProduct4_eq_split_degrees X M i A hA]
  exact taggedBinaryMassProduct_eq_mul M label i A (taggedLeftDegreeMass4 (P := P) X i A)
    (taggedRightDegreeMass4 (P := P) X i (hierarchyRemaining i \ A))

end PAM4D
