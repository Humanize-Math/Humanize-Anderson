import PAM4D.TaggedBinaryMassProduct
import PAM4D.WilsonSourceSum

/-!
# Retained slot degrees through the Wilson connector
-/

open Function Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {V : Type} [Fintype V]

def wilsonSlotTotalDegree (N : ℕ) (n : V → Fin (N + 1)) : ℕ := ∑ v, (n v : ℕ)

/-- Retaining the joint degree places the total cutoff on separate
degree assignments, before taking the absolute profile norms. -/
def wilsonRetainedSlotDegrees (V : Type) [Fintype V] (N : ℕ) : Finset (V → Fin (N + 1)) :=
  univ.filter (fun n ↦ wilsonSlotTotalDegree N n ≤ N)

def wilsonRetainedSplitDegrees (N : ℕ) (i : V) : Finset (TaggedBinaryDegreeIndex N i) :=
  univ.filter (fun w ↦ wilsonSlotTotalDegree N w.1 ≤ N)

theorem wilsonRetainedSplitDegrees_eq_sigma (N : ℕ) (i : V) :
    wilsonRetainedSplitDegrees N i = (wilsonRetainedSlotDegrees V N).sigma
      (fun n ↦ (univ : Finset {ab // ab ∈ antidiagonal (n i : ℕ)})) := by
  ext w
  simp only [wilsonRetainedSplitDegrees, wilsonRetainedSlotDegrees, mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sigma, and_true]

theorem wilsonRetainedSplitDegrees_sum {R : Type*} [AddCommMonoid R] (N : ℕ) (i : V)
    (f : TaggedBinaryDegreeIndex N i → R) :
    (∑ w ∈ wilsonRetainedSplitDegrees N i, f w) =
      ∑ n ∈ wilsonRetainedSlotDegrees V N, ∑ j : {ab // ab ∈ antidiagonal (n i : ℕ)}, f ⟨n,j⟩ := by
  rw [wilsonRetainedSplitDegrees_eq_sigma, Finset.sum_sigma']

def wilsonUpwardDegreeMap (N : ℕ) (i : V) (w : TaggedBinaryDegreeIndex N i) :
    Option (Option (WilsonOtherSlot i)) → Fin (N + 1) := by
  have hw : w.2.1.1 + w.2.1.2 = (w.1 i : ℕ) := Finset.mem_antidiagonal.mp w.2.2
  have hm := (w.1 i).isLt
  exact fun v ↦ v.elim ⟨w.2.1.1, by omega⟩ (fun d ↦ d.elim ⟨w.2.1.2, by omega⟩ (fun j ↦ w.1 j.1))

theorem wilsonUpwardDegreeMap_injective (N : ℕ) (i : V) : Injective (wilsonUpwardDegreeMap N i) := by
  intro w z h
  have h₁ : w.2.1.1 = z.2.1.1 := congrArg (fun g ↦ (g none : ℕ)) h
  have h₂ : w.2.1.2 = z.2.1.2 := congrArg (fun g ↦ (g (some none) : ℕ)) h
  have hp : w.1 = z.1 := by
    funext j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      rw [← Finset.mem_antidiagonal.mp w.2.2, ← Finset.mem_antidiagonal.mp z.2.2, h₁, h₂]
    · have hJ : j ∈ hierarchyRemaining i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
      exact congrFun h (some (some ⟨j, hJ⟩))
  cases w with
  | mk nw dw =>
    cases z with
    | mk nz dz =>
      dsimp only at hp
      subst nz
      have hAll : dw = dz := Subtype.ext (Prod.ext h₁ h₂)
      subst dz
      rfl

theorem wilsonUpwardDegreeMap_total (N : ℕ) (i : V) (w : TaggedBinaryDegreeIndex N i) :
    wilsonSlotTotalDegree N (wilsonUpwardDegreeMap N i w) = wilsonSlotTotalDegree N w.1 := by
  have h₁ : w.2.1.1 + w.2.1.2 = (w.1 i : ℕ) := Finset.mem_antidiagonal.mp w.2.2
  have h₂ : (∑ j : WilsonOtherSlot i, (w.1 j.1 : ℕ)) = ∑ j ∈ hierarchyRemaining i, (w.1 j : ℕ) := by
    change (∑ j ∈ (hierarchyRemaining i).attach, (w.1 j.1 : ℕ)) = _
    exact Finset.sum_attach (hierarchyRemaining i) (fun j ↦ (w.1 j : ℕ))
  unfold wilsonSlotTotalDegree
  simp only [Fintype.sum_option, wilsonUpwardDegreeMap, Option.elim_none, Option.elim_some, Fin.val_mk]
  rw [h₂, ← add_assoc, h₁, add_comm]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ i)

theorem wilsonUpwardDegree_sum_le (N : ℕ) (i : V)
    (F : (Option (Option (WilsonOtherSlot i)) → Fin (N + 1)) → ℝ≥0∞) :
    (∑ w ∈ wilsonRetainedSplitDegrees N i, F (wilsonUpwardDegreeMap N i w)) ≤
      ∑ n ∈ wilsonRetainedSlotDegrees (Option (Option (WilsonOtherSlot i))) N, F n := by
  let e := wilsonUpwardDegreeMap N i
  let S := wilsonRetainedSplitDegrees N i
  have hSub : S.image e ⊆ wilsonRetainedSlotDegrees (Option (Option (WilsonOtherSlot i))) N := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hw' : wilsonSlotTotalDegree N w.1 ≤ N := (Finset.mem_filter.mp hw).2
    simp only [wilsonRetainedSlotDegrees, mem_filter, Finset.mem_univ, true_and]
    exact (wilsonUpwardDegreeMap_total N i w).trans_le hw'
  rw [← Finset.sum_image (fun _ _ _ _ h ↦ wilsonUpwardDegreeMap_injective N i h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ ↦ zero_le _)

theorem wilsonBinaryDegree_total (N : ℕ) (i : V) (A : Finset V) (w : TaggedBinaryDegreeIndex N i) :
    wilsonSlotTotalDegree N (taggedBinaryDegreePair N i A w).1 +
      wilsonSlotTotalDegree N (taggedBinaryDegreePair N i A w).2 = wilsonSlotTotalDegree N w.1 := by
  let e := taggedBinaryDegreePair N i A w
  have h := taggedBinaryDegreePair_lift_sum4 N i A w
  have hSum := congrArg (fun F : V → ℕ ↦ ∑ j, F j) h
  unfold wilsonSlotTotalDegree
  rw [← taggedDaughterLift4_sum e.1, ← taggedDaughterLift4_sum e.2, ← Finset.sum_add_distrib]
  exact hSum

theorem wilsonBinaryDegree_sum_le (N : ℕ) (i : V) (A : Finset V)
    (F : (↥(insert i A) → Fin (N + 1)) → ℝ≥0∞)
    (G : (↥(insert i (hierarchyRemaining i \ A)) → Fin (N + 1)) → ℝ≥0∞) :
    (∑ w ∈ wilsonRetainedSplitDegrees N i, F ((taggedBinaryDegreePair N i A w).1) *
      G ((taggedBinaryDegreePair N i A w).2)) ≤
      (∑ a ∈ wilsonRetainedSlotDegrees (↥(insert i A)) N, F a) *
      (∑ b ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ A))) N, G b) := by
  let e := taggedBinaryDegreePair N i A
  let S := wilsonRetainedSplitDegrees N i
  let F₀ := wilsonRetainedSlotDegrees (↥(insert i A)) N
  let G₀ := wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ A))) N
  have hSub : S.image e ⊆ F₀ ×ˢ G₀ := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    have hw' : wilsonSlotTotalDegree N w.1 ≤ N := (Finset.mem_filter.mp hw).2
    have hTot := wilsonBinaryDegree_total N i A w
    simp only [F₀, G₀, Finset.mem_product, wilsonRetainedSlotDegrees, mem_filter, Finset.mem_univ, true_and]
    change wilsonSlotTotalDegree N (e w).1 ≤ N ∧ wilsonSlotTotalDegree N (e w).2 ≤ N
    dsimp only [e]
    omega
  let f (z : (↥(insert i A) → Fin (N + 1)) × (↥(insert i (hierarchyRemaining i \ A)) → Fin (N + 1))) := F z.1 * G z.2
  calc
    _ = ∑ z ∈ S.image e, f z := (Finset.sum_image (fun _ _ _ _ h ↦ taggedBinaryDegreePair_injective N i A h)).symm
    _ ≤ ∑ z ∈ F₀ ×ˢ G₀, f z := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ ↦ zero_le _)
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ G (F a)).symm

def wilsonBlockInsertEquiv (i : V) (A : Finset V) (hi : i ∉ A) :
    Option (WilsonBlockSlot A) ≃ ↥(insert i A) where
  toFun := fun j ↦ j.elim ⟨i, mem_insert_self _ _⟩ (fun j ↦ ⟨j.1, mem_insert_of_mem j.2⟩)
  invFun := fun j ↦ if hj : j.1 = i then none else some ⟨j.1, (mem_insert.mp j.2).resolve_left hj⟩
  left_inv := by
    intro j
    cases j with
    | none => simp
    | some j =>
      have h : j.1 ≠ i := fun h ↦ hi (h ▸ j.2)
      simp [h]
  right_inv := by
    intro j
    apply Subtype.ext
    by_cases hj : j.1 = i <;> simp [hj]

theorem wilsonRetainedSlotDegrees_sum_relabel {I J R : Type} [Fintype I] [Fintype J] [AddCommMonoid R]
    (N : ℕ) (e : I ≃ J) (f : (I → Fin (N + 1)) → R) :
    (∑ a ∈ wilsonRetainedSlotDegrees J N, f (a ∘ e)) = ∑ b ∈ wilsonRetainedSlotDegrees I N, f b := by
  apply Finset.sum_bij (fun a _ ↦ a ∘ e)
  · intro a ha
    simp only [wilsonRetainedSlotDegrees, mem_filter, Finset.mem_univ, true_and] at ha ⊢
    change (∑ i, (a (e i) : ℕ)) ≤ N
    exact (e.sum_comp (fun j ↦ (a j : ℕ))).trans_le ha
  · intro a b _ _ h
    exact funext fun j ↦ by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm j)
  · intro b hb
    refine ⟨b ∘ e.symm, ?_, ?_⟩
    · simp only [wilsonRetainedSlotDegrees, mem_filter, Finset.mem_univ, true_and] at hb ⊢
      change (∑ j, (b (e.symm j) : ℕ)) ≤ N
      exact (e.symm.sum_comp (fun j ↦ (b j : ℕ))).trans_le hb
    · exact funext fun i ↦ by simp
  · simp

set_option maxHeartbeats 650000 in
theorem wilsonRetainedDegree_source_sum_le (N : ℕ)
    (U : (i : V) → (Option (Option (WilsonOtherSlot i)) → Fin (N + 1)) → ℝ≥0∞)
    (F : (i : V) → (B : WilsonEndpointSplit i) → (↥(insert i B.1) → Fin (N + 1)) → ℝ≥0∞)
    (G : (i : V) → (B : WilsonEndpointSplit i) →
      (↥(insert i (hierarchyRemaining i \ B.1)) → Fin (N + 1)) → ℝ≥0∞) :
    (∑ n ∈ wilsonRetainedSlotDegrees V N, ∑ i, ∑ j : {ab // ab ∈ antidiagonal (n i : ℕ)},
      (U i (wilsonUpwardDegreeMap N i ⟨n,j⟩) + (∑ B : WilsonEndpointSplit i,
        F i B (taggedBinaryDegreePair N i B.1 ⟨n,j⟩).1 * G i B (taggedBinaryDegreePair N i B.1 ⟨n,j⟩).2))) ≤
    (∑ i, ((∑ d ∈ wilsonRetainedSlotDegrees (Option (Option (WilsonOtherSlot i))) N, U i d) +
      (∑ B : WilsonEndpointSplit i, (∑ d ∈ wilsonRetainedSlotDegrees (↥(insert i B.1)) N, F i B d) *
        (∑ d ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ B.1))) N, G i B d)))) := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← wilsonRetainedSplitDegrees_sum N i
    (fun w ↦ U i (wilsonUpwardDegreeMap N i w) + ∑ B : WilsonEndpointSplit i,
      F i B (taggedBinaryDegreePair N i B.1 w).1 * G i B (taggedBinaryDegreePair N i B.1 w).2)]
  rw [Finset.sum_add_distrib]
  refine add_le_add (wilsonUpwardDegree_sum_le N i (U i)) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun B _ ↦ wilsonBinaryDegree_sum_le N i B.1 (F i B) (G i B))

end PAM4D
