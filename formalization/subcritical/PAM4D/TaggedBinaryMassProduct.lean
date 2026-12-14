import PAM4D.TaggedStochasticDegreeSum
import PAM4D.TaggedStochasticCoefficients

/-!
# Exact retained product of the two independently projected daughters
-/

open Function Finset
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V : Type*} [Fintype V]

/-- Extend a degree tuple by zero off its own daughter block. -/
def taggedDaughterLift4 {M : ℕ} {S : Finset V} (a : S → Fin (M+1)) (v : V) : ℕ :=
  if h : v ∈ S then (a ⟨v,h⟩ : ℕ) else 0

theorem taggedDaughterLift4_sum {M : ℕ} {S : Finset V} (a : S → Fin (M+1)) :
    (∑ v, taggedDaughterLift4 a v) = ∑ v : S, (a v : ℕ) := by
  calc
    _ = ∑ v ∈ S, taggedDaughterLift4 a v := (Finset.sum_subset (subset_univ S) (fun v _ hv => by
      simp only [taggedDaughterLift4,dif_neg hv])).symm
    _ = ∑ v ∈ S.attach, taggedDaughterLift4 a v.1 := (Finset.sum_attach S _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [taggedDaughterLift4,dif_pos v.property]

theorem taggedBinaryDegreePair_lift_sum4 (M : ℕ) (i : V) (A : Finset V)
    (w : TaggedBinaryDegreeIndex M i) :
    taggedDaughterLift4 (taggedBinaryDegreePair M i A w).1 +
      taggedDaughterLift4 (taggedBinaryDegreePair M i A w).2 = fun v => (w.1 v : ℕ) := by
  funext v
  by_cases h : v = i
  · subst v
    simpa [taggedDaughterLift4, taggedBinaryDegreePair] using Finset.mem_antidiagonal.mp w.2.2
  · have hR : v ∈ hierarchyRemaining i := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
    by_cases hL : v ∈ A
    · simp [taggedDaughterLift4, taggedBinaryDegreePair,h,hL,Finset.mem_sdiff]
    · simp [taggedDaughterLift4, taggedBinaryDegreePair,h,hL,hR,Finset.mem_sdiff]

theorem taggedBinaryDegreePair_total4 (M : ℕ) (i : V) (A : Finset V) (w : TaggedBinaryDegreeIndex M i) :
    (∑ v, (((taggedBinaryDegreePair M i A w).1 v) : ℕ)) +
      (∑ v, (((taggedBinaryDegreePair M i A w).2 v) : ℕ)) = ∑ v, (w.1 v : ℕ) := by
  rw [← taggedDaughterLift4_sum,← taggedDaughterLift4_sum,← Finset.sum_add_distrib]
  exact congrArg (fun f : V → ℕ => ∑ v, f v) (taggedBinaryDegreePair_lift_sum4 M i A w)

theorem taggedBinaryDegreePair_mem_image4 (M : ℕ) (i : V) (A : Finset V)
    (a : ↥(insert i A) → Fin (M+1)) (b : ↥(insert i (hierarchyRemaining i \ A)) → Fin (M+1))
    (hM : taggedDaughterLift4 a i + taggedDaughterLift4 b i ≤ M) :
    (a,b) ∈ (Finset.univ : Finset (TaggedBinaryDegreeIndex M i)).image (taggedBinaryDegreePair M i A) := by
  let d := a ⟨i,Finset.mem_insert_self _ _⟩
  let e := b ⟨i,Finset.mem_insert_self _ _⟩
  have hr : (d : ℕ) + (e : ℕ) < M+1 := by
    simpa only [taggedDaughterLift4, Finset.mem_insert_self, dif_pos, Nat.lt_succ_iff] using hM
  let D := hierarchyRemaining i \ A
  let n (j : V) : Fin (M+1) := if hj : j = i then ⟨(d : ℕ) + (e : ℕ),hr⟩ else
    if h : j ∈ A then a ⟨j,Finset.mem_insert_of_mem h⟩ else
      b ⟨j,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,h⟩)⟩
  have hSum : (d : ℕ) + (e : ℕ) = (n i : ℕ) := by simp [n]
  let w : TaggedBinaryDegreeIndex M i := ⟨n,⟨((d : ℕ),(e : ℕ)),Finset.mem_antidiagonal.mpr hSum⟩⟩
  refine Finset.mem_image.mpr ⟨w,Finset.mem_univ _,?_⟩
  apply Prod.ext
  · funext j
    by_cases hj : j.val = i
    · have he : j = ⟨i,Finset.mem_insert_self _ _⟩ := Subtype.ext hj
      rw [he]
      exact Fin.ext (by simp [taggedBinaryDegreePair,w,d])
    · have hjA : j.val ∈ A := (Finset.mem_insert.mp j.property).resolve_left hj
      simp [taggedBinaryDegreePair,w,n,hj,hjA]
  · funext j
    by_cases hj : j.val = i
    · have he : j = ⟨i,Finset.mem_insert_self _ _⟩ := Subtype.ext hj
      rw [he]
      exact Fin.ext (by simp [taggedBinaryDegreePair,w,e])
    · have hjD : j.val ∈ D := (Finset.mem_insert.mp j.property).resolve_left hj
      have hjA : j.val ∉ A := (Finset.mem_sdiff.mp hjD).2
      simp [taggedBinaryDegreePair,w,n,hj,hjA]

/-- Grouping the actual finite antidiagonal degree sum of two daughter
masses is exactly multiplication in the retained two-tag algebra. Every
extra unconstrained pair is killed by the original total degree cutoff. -/
theorem taggedBinaryMassProduct_eq_mul (M : ℕ) (label : V → Fin 2) (i : V) (A : Finset V)
    (F : (↥(insert i A) → Fin (M+1)) → ℂ)
    (G : (↥(insert i (hierarchyRemaining i \ A)) → Fin (M+1)) → ℂ) :
    (∑ w : TaggedBinaryDegreeIndex M i,
      (F ((taggedBinaryDegreePair M i A w).1) * G ((taggedBinaryDegreePair M i A w).2)) •
        taggedSlotMonomial M label (fun v => (w.1 v : ℕ))) =
      (∑ a, F a • taggedSlotMonomial M label (taggedDaughterLift4 a)) *
        (∑ b, G b • taggedSlotMonomial M label (taggedDaughterLift4 b)) := by
  let e := taggedBinaryDegreePair M i A
  let S := (Finset.univ : Finset (TaggedBinaryDegreeIndex M i)).image e
  let f (z : (↥(insert i A) → Fin (M+1)) × (↥(insert i (hierarchyRemaining i \ A)) → Fin (M+1))) :=
    (F z.1 * G z.2) • taggedSlotMonomial M label (taggedDaughterLift4 z.1 + taggedDaughterLift4 z.2)
  have hImage : (∑ z ∈ S, f z) = ∑ w : TaggedBinaryDegreeIndex M i, f (e w) :=
    Finset.sum_image (fun _ _ _ _ h => taggedBinaryDegreePair_injective M i A h)
  have hDegree (z : (↥(insert i A) → Fin (M+1)) × (↥(insert i (hierarchyRemaining i \ A)) → Fin (M+1)))
      (hz : z ∉ S) : M < ∑ j, (taggedDaughterLift4 z.1 + taggedDaughterLift4 z.2) j := by
    have hRoot : M < taggedDaughterLift4 z.1 i + taggedDaughterLift4 z.2 i :=
      lt_of_not_ge fun h => hz (taggedBinaryDegreePair_mem_image4 M i A z.1 z.2 h)
    exact hRoot.trans_le (Finset.single_le_sum (f := taggedDaughterLift4 z.1 + taggedDaughterLift4 z.2)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have hZero (z : (↥(insert i A) → Fin (M+1)) × (↥(insert i (hierarchyRemaining i \ A)) → Fin (M+1)))
      (_ : z ∈ Finset.univ) (hz : z ∉ S) : f z = 0 := by
    unfold f
    rw [taggedSlotMonomial_eq_zero_of_degree label _ (hDegree z hz), smul_zero]
  calc
    _ = ∑ w : TaggedBinaryDegreeIndex M i, f (e w) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [f,e,taggedBinaryDegreePair_lift_sum4 M i A w]
    _ = ∑ z ∈ S, f z := hImage.symm
    _ = ∑ z, f z := Finset.sum_subset (Finset.subset_univ _) hZero
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [f, smul_mul_smul_comm, taggedSlotMonomial_mul]

end PAM4D
