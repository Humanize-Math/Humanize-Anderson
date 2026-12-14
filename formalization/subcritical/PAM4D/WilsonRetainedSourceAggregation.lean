import PAM4D.WilsonRetainedDegreeSplit
import Mathlib.Data.Nat.Choose.Sum

/-!
# Regroup the retained norm of source daughters by arity
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonSlotEndpointFamily {I : Type} [Fintype I] (X : V → ℕ → T → T → Ω → ℂ)
    (d : I → V) (n : I → ℕ) : (I × Bool → T) → ℂ :=
  wilsonEndpointFamily (P := P) (fun v ↦ X (d v) (n v))

def wilsonSlotEndpointNorm {I : Type} [Fintype I] (r : ℝ) (p : ℕ)
    (X : V → ℕ → T → T → Ω → ℂ) (d : I → V) (n : I → ℕ) : ℝ≥0∞ :=
  aritySpatialScale r (Fintype.card I) * endpointAnchoredNorm r p (wilsonSlotEndpointFamily (P := P) X d n)

theorem wilsonOtherSlot_card (i : V) : Fintype.card (WilsonOtherSlot i) = Fintype.card V - 1 := by
  rw [Fintype.card_coe, hierarchyRemaining, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

theorem wilsonUpwardSlot_card (i : V) : Fintype.card (Option (Option (WilsonOtherSlot i))) = Fintype.card V + 1 := by
  have h : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  simp only [Fintype.card_option, wilsonOtherSlot_card]
  omega

def wilsonUpwardSlotLabel (i : V) (v : Option (Option (WilsonOtherSlot i))) : V :=
  v.elim i (fun q ↦ q.elim i Subtype.val)

def wilsonBinarySlotLabel (i : V) {A : Finset V} (v : Option (WilsonBlockSlot A)) : V := v.elim i Subtype.val

theorem wilsonUpwardDegree_norm_eq (r : ℝ) (p N : ℕ)
    (X : V → ℕ → T → T → Ω → ℂ) (i : V) (w : TaggedBinaryDegreeIndex N i)
    (hF : Measurable (wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i)
      (fun j ↦ (wilsonUpwardDegreeMap N i w j : ℕ))))
    (hS : ∀ a z, wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i)
      (fun j ↦ (wilsonUpwardDegreeMap N i w j : ℕ)) (fun k ↦ a + z k) =
        wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i) (fun j ↦ (wilsonUpwardDegreeMap N i w j : ℕ)) z) :
    aritySpatialScale r (Fintype.card V + 1) * endpointAnchoredNorm r p
      (wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (w.1 v : ℕ)) w.2.1.1 w.2.1.2) =
    wilsonSlotEndpointNorm (P := P) r p X (wilsonUpwardSlotLabel i) (fun j ↦ (wilsonUpwardDegreeMap N i w j : ℕ)) := by
  let F := wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i) (fun j ↦ (wilsonUpwardDegreeMap N i w j : ℕ))
  have hEq : wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (w.1 v : ℕ)) w.2.1.1 w.2.1.2 =
      (fun z ↦ F (z ∘ wilsonUpwardEndpointIndex i)) := by
    funext z
    unfold wilsonUpwardEndpointFamily F wilsonSlotEndpointFamily
    congr 1
    funext v
    rcases v with (_ | _ | v) <;> rfl
  have hN := endpointAnchoredNorm_reindex (none : Option (Option (V × Bool)))
    (wilsonUpwardEndpointIndex i).symm r p F hF hS
  rw [Equiv.symm_symm] at hN
  rw [hEq, hN]
  unfold wilsonSlotEndpointNorm
  rw [wilsonUpwardSlot_card]

theorem wilsonBinaryDegree_left_apply (N : ℕ) (i : V) {A : Finset V} (hi : i ∉ A)
    (w : TaggedBinaryDegreeIndex N i) (v : Option (WilsonBlockSlot A)) :
    ((taggedBinaryDegreePair N i A w).1 (wilsonBlockInsertEquiv i A hi v) : ℕ) =
      v.elim w.2.1.1 (fun j ↦ (w.1 j : ℕ)) := by
  cases v with
  | none => simp [taggedBinaryDegreePair, wilsonBlockInsertEquiv]
  | some v =>
    have h : v.1 ≠ i := fun h ↦ hi (h ▸ v.2)
    simp [taggedBinaryDegreePair, wilsonBlockInsertEquiv, h]

theorem wilsonBinaryDegree_right_apply (N : ℕ) (i : V) (A : Finset V) (w : TaggedBinaryDegreeIndex N i)
    (hi : i ∉ hierarchyRemaining i \ A) (v : Option (WilsonBlockSlot (hierarchyRemaining i \ A))) :
    ((taggedBinaryDegreePair N i A w).2 (wilsonBlockInsertEquiv i (hierarchyRemaining i \ A) hi v) : ℕ) =
      v.elim w.2.1.2 (fun j ↦ (w.1 j : ℕ)) := by
  cases v with
  | none => simp [taggedBinaryDegreePair, wilsonBlockInsertEquiv]
  | some v =>
    have h : v.1 ≠ i := fun h ↦ hi (Eq.mp (congrArg (fun q : V ↦ q ∈ hierarchyRemaining i \ A) h) v.2)
    simp [taggedBinaryDegreePair, wilsonBlockInsertEquiv, h]

theorem wilsonBinarySlot_norm_eq (r : ℝ) (p : ℕ)
    (X : V → ℕ → T → T → Ω → ℂ) (i : V) (n : V → ℕ) (a : ℕ) (B : Finset V)
    (d : Option (WilsonBlockSlot B) → ℕ) (hd : ∀ v, d v = v.elim a (fun j ↦ n j.1))
    (hM : Measurable (wilsonSlotEndpointFamily (P := P) X (wilsonBinarySlotLabel i) d))
    (hS : ∀ b z, wilsonSlotEndpointFamily (P := P) X (wilsonBinarySlotLabel i) d (fun j ↦ b + z j) =
      wilsonSlotEndpointFamily (P := P) X (wilsonBinarySlotLabel i) d z) :
    (aritySpatialScale r (B.card + 1) * endpointAnchoredNorm r p (wilsonLeftEndpointFamily (P := P) X i n a B) =
      wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) d) ∧
    (aritySpatialScale r (B.card + 1) * endpointAnchoredNorm r p (wilsonRightEndpointFamily (P := P) X i n a B) =
      wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) d) := by
  let F := wilsonSlotEndpointFamily (P := P) X (wilsonBinarySlotLabel i) d
  have hEq (v : Option (WilsonBlockSlot B)) : v.elim (X i a) (fun j ↦ X j.1 (n j.1)) =
      X (wilsonBinarySlotLabel i v) (d v) := by rw [hd]; cases v <;> rfl
  have hC : Fintype.card (Option (WilsonBlockSlot B)) = B.card + 1 := by simp
  constructor
  · unfold wilsonLeftEndpointFamily
    simp_rw [hEq]
    change aritySpatialScale r (B.card + 1) * endpointAnchoredNorm r p (fun z ↦ F (z ∘ wilsonLeftEndpointIndex B)) = _
    have hN := endpointAnchoredNorm_reindex (none : Option (WilsonBlockExterior B)) (wilsonLeftEndpointIndex B).symm
      r p F hM hS
    rw [Equiv.symm_symm] at hN
    rw [hN, wilsonSlotEndpointNorm, hC]
  · unfold wilsonRightEndpointFamily
    simp_rw [hEq]
    change aritySpatialScale r (B.card + 1) * endpointAnchoredNorm r p (fun z ↦ F (z ∘ wilsonRightEndpointIndex B)) = _
    have hN := endpointAnchoredNorm_reindex (none : Option (WilsonBlockExterior B)) (wilsonRightEndpointIndex B).symm
      r p F hM hS
    rw [Equiv.symm_symm] at hN
    rw [hN, wilsonSlotEndpointNorm, hC]

theorem wilsonBlock_not_root (i : V) (B : WilsonEndpointSplit i) : i ∉ B.1 :=
  fun h ↦ (Finset.not_mem_erase i Finset.univ) ((mem_powerset.mp B.2) h)

theorem wilsonComplement_not_root (i : V) (B : Finset V) : i ∉ hierarchyRemaining i \ B :=
  fun h ↦ (Finset.not_mem_erase i Finset.univ) (Finset.mem_sdiff.mp h).1

set_option maxHeartbeats 950000 in
theorem wilsonRetainedDaughterNorms_le (r : ℝ) (p N : ℕ) (X : V → ℕ → T → T → Ω → ℂ)
    (Y : ℕ → ℝ≥0∞)
    (hReg : ∀ {I : Type} [Fintype I] (_root : I) (d : I → V) (n : I → ℕ),
      let F := wilsonSlotEndpointFamily (P := P) X d n
      Measurable F ∧ ∀ a z, F (fun j ↦ a + z j) = F z)
    (hCap : ∀ {I : Type} [Fintype I] (_root : I) (d : I → V),
      (∑ n ∈ wilsonRetainedSlotDegrees I N,
        wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ≤ Y (Fintype.card I)) :
    let k := Fintype.card V
    (∑ n ∈ wilsonRetainedSlotDegrees V N, ∑ i, ∑ j : WilsonDegreeSplit (fun v ↦ (n v : ℕ)) i,
      (aritySpatialScale r (k + 1) * endpointAnchoredNorm r p
        (wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 j.1.2) +
        ∑ B : WilsonEndpointSplit i,
          (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
            (wilsonLeftEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 B.1)) *
          (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
            (wilsonRightEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.2 (hierarchyRemaining i \ B.1))))) ≤
    ∑ i : V, (Y (k + 1) + ∑ B : WilsonEndpointSplit i, Y (B.1.card + 1) * Y ((hierarchyRemaining i \ B.1).card + 1)) := by
  intro k
  let U (i : V) (d : Option (Option (WilsonOtherSlot i)) → Fin (N + 1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonUpwardSlotLabel i) (fun v ↦ (d v : ℕ))
  let F (i : V) (B : WilsonEndpointSplit i) (d : ↥(insert i B.1) → Fin (N + 1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel (A := B.1) i)
      (fun v ↦ (d (wilsonBlockInsertEquiv i B.1 (wilsonBlock_not_root i B) v) : ℕ))
  let G (i : V) (B : WilsonEndpointSplit i) (d : ↥(insert i (hierarchyRemaining i \ B.1)) → Fin (N + 1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel (A := hierarchyRemaining i \ B.1) i)
      (fun v ↦ (d (wilsonBlockInsertEquiv i (hierarchyRemaining i \ B.1) (wilsonComplement_not_root i B.1) v) : ℕ))
  have hU (i : V) (w : TaggedBinaryDegreeIndex N i) := hReg none (wilsonUpwardSlotLabel i)
    (fun j ↦ (wilsonUpwardDegreeMap N i w j : ℕ))
  have hB (i : V) (w : TaggedBinaryDegreeIndex N i) (B : WilsonEndpointSplit i) :
      (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
        (wilsonLeftEndpointFamily (P := P) X i (fun v ↦ (w.1 v : ℕ)) w.2.1.1 B.1)) *
      (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
        (wilsonRightEndpointFamily (P := P) X i (fun v ↦ (w.1 v : ℕ)) w.2.1.2 (hierarchyRemaining i \ B.1))) =
       F i B (taggedBinaryDegreePair N i B.1 w).1 * G i B (taggedBinaryDegreePair N i B.1 w).2 := by
    let dL := fun v ↦ (((taggedBinaryDegreePair N i B.1 w).1)
      (wilsonBlockInsertEquiv i B.1 (wilsonBlock_not_root i B) v) : ℕ)
    let dR := fun v ↦ (((taggedBinaryDegreePair N i B.1 w).2)
      (wilsonBlockInsertEquiv i (hierarchyRemaining i \ B.1) (wilsonComplement_not_root i B.1) v) : ℕ)
    obtain ⟨hl, hls⟩ := hReg none (wilsonBinarySlotLabel i) dL
    obtain ⟨hr, hrs⟩ := hReg none (wilsonBinarySlotLabel i) dR
    exact congrArg₂ (· * ·)
      (wilsonBinarySlot_norm_eq r p X i (fun v ↦ (w.1 v : ℕ)) w.2.1.1 B.1 dL
        (wilsonBinaryDegree_left_apply N i (wilsonBlock_not_root i B) w) hl hls).1
      (wilsonBinarySlot_norm_eq r p X i (fun v ↦ (w.1 v : ℕ)) w.2.1.2 (hierarchyRemaining i \ B.1) dR
        (wilsonBinaryDegree_right_apply N i B.1 w (wilsonComplement_not_root i B.1)) hr hrs).2
  have hMatch : (∑ n ∈ wilsonRetainedSlotDegrees V N, ∑ i, ∑ j : WilsonDegreeSplit (fun v ↦ (n v : ℕ)) i,
      (aritySpatialScale r (k + 1) * endpointAnchoredNorm r p
        (wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 j.1.2) +
        ∑ B : WilsonEndpointSplit i,
          (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
            (wilsonLeftEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 B.1)) *
          (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
            (wilsonRightEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.2 (hierarchyRemaining i \ B.1))))) =
      ∑ n ∈ wilsonRetainedSlotDegrees V N, ∑ i, ∑ j : WilsonDegreeSplit (fun v ↦ (n v : ℕ)) i,
        (U i (wilsonUpwardDegreeMap N i ⟨n,j⟩) + ∑ B : WilsonEndpointSplit i,
          F i B (taggedBinaryDegreePair N i B.1 ⟨n,j⟩).1 * G i B (taggedBinaryDegreePair N i B.1 ⟨n,j⟩).2) := by
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg₂ (· + ·) (wilsonUpwardDegree_norm_eq r p N X i ⟨n,j⟩ (hU i ⟨n,j⟩).1 (hU i ⟨n,j⟩).2)
      (Finset.sum_congr rfl fun B _ ↦ hB i ⟨n,j⟩ B)
  rw [hMatch]
  refine (wilsonRetainedDegree_source_sum_le N U F G).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hU' := hCap none (wilsonUpwardSlotLabel i)
  rw [wilsonUpwardSlot_card] at hU'
  refine add_le_add hU' (Finset.sum_le_sum fun B _ ↦ ?_)
  have hEqL : (∑ d ∈ wilsonRetainedSlotDegrees (↥(insert i B.1)) N, F i B d) =
      ∑ d ∈ wilsonRetainedSlotDegrees (Option (WilsonBlockSlot B.1)) N,
        wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) (fun v ↦ (d v : ℕ)) :=
    wilsonRetainedSlotDegrees_sum_relabel N (wilsonBlockInsertEquiv i B.1 (wilsonBlock_not_root i B))
      (fun d ↦ wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) (fun v ↦ (d v : ℕ)))
  have hEqR : (∑ d ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ B.1))) N, G i B d) =
      ∑ d ∈ wilsonRetainedSlotDegrees (Option (WilsonBlockSlot (hierarchyRemaining i \ B.1))) N,
        wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) (fun v ↦ (d v : ℕ)) :=
    wilsonRetainedSlotDegrees_sum_relabel N (wilsonBlockInsertEquiv i _ (wilsonComplement_not_root i B.1))
      (fun d ↦ wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) (fun v ↦ (d v : ℕ)))
  rw [hEqL, hEqR]
  have hL := hCap (none : Option (WilsonBlockSlot B.1)) (wilsonBinarySlotLabel i)
  have hR := hCap (none : Option (WilsonBlockSlot (hierarchyRemaining i \ B.1))) (wilsonBinarySlotLabel i)
  simpa only [Fintype.card_option, Fintype.card_coe] using mul_le_mul' hL hR

theorem wilsonEndpointSplit_sum_by_card (Y : ℕ → ℝ≥0∞) (i : V) :
    let k := Fintype.card V
    (∑ B : WilsonEndpointSplit i, Y (B.1.card + 1) * Y ((hierarchyRemaining i \ B.1).card + 1)) =
      ∑ a ∈ range k, ((k - 1).choose a : ℝ≥0∞) * (Y (a + 1) * Y (k - a)) := by
  intro k
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨i⟩
  have hCard : (hierarchyRemaining i).card = k - 1 := by
    rw [hierarchyRemaining, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let f (a : ℕ) := Y (a + 1) * Y (k - a)
  have hP (B : WilsonEndpointSplit i) : ((hierarchyRemaining i \ B.1).card + 1) = k - B.1.card := by
    have h := Finset.card_sdiff_add_card_eq_card (mem_powerset.mp B.2)
    omega
  have hEq : (∑ B : WilsonEndpointSplit i, Y (B.1.card + 1) * Y ((hierarchyRemaining i \ B.1).card + 1)) =
      ∑ b ∈ (hierarchyRemaining i).powerset.attach, f b.1.card := by
    exact Finset.sum_congr rfl fun B _ ↦ by rw [hP B]
  have hAttach := Finset.sum_attach (hierarchyRemaining i).powerset (fun b ↦ f b.card)
  rw [hEq, hAttach, Finset.sum_powerset_apply_card f, hCard]
  simp only [show k - 1 + 1 = k by omega, nsmul_eq_mul, f]

theorem wilsonNormalizedSource_arityPolynomial (Y : ℕ → ℝ≥0∞) :
    let k := Fintype.card V
    (∑ i : V, (Y (k + 1) + ∑ B : WilsonEndpointSplit i, Y (B.1.card + 1) * Y ((hierarchyRemaining i \ B.1).card + 1))) =
      (k : ℝ≥0∞) * (Y (k + 1) + ∑ a ∈ range k, ((k - 1).choose a : ℝ≥0∞) * (Y (a + 1) * Y (k - a))) := by
  intro k
  simp_rw [wilsonEndpointSplit_sum_by_card]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end PAM4D
