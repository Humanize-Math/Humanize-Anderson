import PAM4D.WilsonPhysicalRetainedSource
import PAM4D.TaggedProjectedIntegrability

/-!
# The upward and singleton contributions in the third cumulant
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedThirdFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

/-- Separate the two mean–third splits and the upward term from the
covariance–covariance contractions of the actual retained third source. -/
def taggedThirdHighEndpointSource4 (X : Fin 3 → ℕ → T → T → Ω → ℂ) (H : Fin 3 → T → ℂ)
    (n : Fin 3 → ℕ) (z : Fin 3 × Bool → T) : ℂ :=
  ∑ i, ∑ j : WilsonDegreeSplit n i, (wilsonCompleteUpwardTerm (P := P) X H n i j z +
    ∑ B : WilsonEndpointSplit i, if B.1.card = 1 then 0 else wilsonCompleteBinaryTerm (P := P) X H n i j B z)

def taggedThirdBinary22EndpointSource4 (X : Fin 3 → ℕ → T → T → Ω → ℂ) (H : Fin 3 → T → ℂ)
    (n : Fin 3 → ℕ) (z : Fin 3 × Bool → T) : ℂ :=
  ∑ i, ∑ j : WilsonDegreeSplit n i, ∑ B : WilsonEndpointSplit i,
    if B.1.card = 1 then wilsonCompleteBinaryTerm (P := P) X H n i j B z else 0

theorem wilsonCompleteConnectorSum_third_split (X : Fin 3 → ℕ → T → T → Ω → ℂ) (H : Fin 3 → T → ℂ)
    (n : Fin 3 → ℕ) (z : Fin 3 × Bool → T) :
    wilsonCompleteConnectorSum (P := P) X H n z =
      taggedThirdHighEndpointSource4 (P := P) X H n z + taggedThirdBinary22EndpointSource4 (P := P) X H n z := by
  unfold wilsonCompleteConnectorSum taggedThirdHighEndpointSource4 taggedThirdBinary22EndpointSource4
  simp_rw [← Finset.sum_add_distrib, add_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ + ·) ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ => by by_cases h : B.1.card = 1 <;> simp [h]

private theorem taggedThird_not22_aritySum (Y : ℕ → ℝ≥0∞) (i : Fin 3) :
    (∑ B : WilsonEndpointSplit i, if B.1.card = 1 then 0 else Y (B.1.card+1)*Y ((hierarchyRemaining i \ B.1).card+1)) =
      2 * (Y 1 * Y 3) := by
  have hRest : (hierarchyRemaining i).card = 2 := by
    rw [hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  let F (a : ℕ) := if a = 1 then 0 else Y (a+1)*Y (3-a)
  have hTerm (B : WilsonEndpointSplit i) :
      (if B.1.card = 1 then 0 else Y (B.1.card+1)*Y ((hierarchyRemaining i \ B.1).card+1)) = F B.1.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp B.2)
    rw [hRest] at h
    have he : (hierarchyRemaining i \ B.1).card+1 = 3-B.1.card := by omega
    simp only [F,he]
  simp_rw [hTerm]
  change (∑ B ∈ (hierarchyRemaining i).powerset.attach, F B.1.card) = _
  have hAttach := Finset.sum_attach (hierarchyRemaining i).powerset (fun b => F b.card)
  rw [hAttach, Finset.sum_powerset_apply_card, hRest]
  simp only [F, Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_self]
  norm_num [mul_comm (Y 3) (Y 1), two_mul]

set_option maxHeartbeats 1300000 in
/-- The retained weights of the actual upward `(4)` and singleton
`(1,3)/(3,1)` daughter channels. The `(2,2)` channel is isolated for
the physical diagonal cancellation. -/
theorem taggedThird_highDaughterNorms_le (r : ℝ) (p M : ℕ) (X : Fin 3 → ℕ → T → T → Ω → ℂ)
    (Y : ℕ → ℝ≥0∞)
    (hReg : ∀ {I : Type} [Fintype I] (_root : I) (d : I → Fin 3) (n : I → ℕ),
      let F := wilsonSlotEndpointFamily (P := P) X d n
      Measurable F ∧ ∀ a z, F (fun j => a+z j) = F z)
    (hCap : ∀ {I : Type} [Fintype I] (_root : I) (d : I → Fin 3),
      (∑ n ∈ wilsonRetainedSlotDegrees I M,
        wilsonSlotEndpointNorm (P := P) r p X d (fun v => (n v:ℕ))) ≤ Y (Fintype.card I)) :
    (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, ∑ i, ∑ j : WilsonDegreeSplit (fun v => (n v:ℕ)) i,
      (aritySpatialScale r 4 * endpointAnchoredNorm r p
        (wilsonUpwardEndpointFamily (P := P) X i (fun v => (n v:ℕ)) j.1.1 j.1.2) +
        ∑ B : WilsonEndpointSplit i, if B.1.card = 1 then 0 else
          (aritySpatialScale r (B.1.card+1) * endpointAnchoredNorm r p
            (wilsonLeftEndpointFamily (P := P) X i (fun v => (n v:ℕ)) j.1.1 B.1)) *
          (aritySpatialScale r ((hierarchyRemaining i \ B.1).card+1) * endpointAnchoredNorm r p
            (wilsonRightEndpointFamily (P := P) X i (fun v => (n v:ℕ)) j.1.2 (hierarchyRemaining i \ B.1))))) ≤
      3 * (Y 4 + 2 * (Y 1 * Y 3)) := by
  let U (i : Fin 3) (d : Option (Option (WilsonOtherSlot i)) → Fin (M+1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonUpwardSlotLabel i) (fun v => (d v:ℕ))
  let F (i : Fin 3) (B : WilsonEndpointSplit i) (d : ↥(insert i B.1) → Fin (M+1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel (A := B.1) i)
      (fun v => (d (wilsonBlockInsertEquiv i B.1 (wilsonBlock_not_root i B) v) : ℕ))
  let G (i : Fin 3) (B : WilsonEndpointSplit i) (d : ↥(insert i (hierarchyRemaining i \ B.1)) → Fin (M+1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel (A := hierarchyRemaining i \ B.1) i)
      (fun v => (d (wilsonBlockInsertEquiv i _ (wilsonComplement_not_root i B.1) v) : ℕ))
  let F' (i : Fin 3) (B : WilsonEndpointSplit i) (d : ↥(insert i B.1) → Fin (M+1)) :=
    if B.1.card = 1 then 0 else F i B d
  have hU (i : Fin 3) (w : TaggedBinaryDegreeIndex M i) := hReg none (wilsonUpwardSlotLabel i)
    (fun j => (wilsonUpwardDegreeMap M i w j : ℕ))
  have hB (i : Fin 3) (w : TaggedBinaryDegreeIndex M i) (B : WilsonEndpointSplit i) :
      (if B.1.card = 1 then 0 else (aritySpatialScale r (B.1.card+1) * endpointAnchoredNorm r p
        (wilsonLeftEndpointFamily (P := P) X i (fun v => (w.1 v:ℕ)) w.2.1.1 B.1)) *
      (aritySpatialScale r ((hierarchyRemaining i \ B.1).card+1) * endpointAnchoredNorm r p
        (wilsonRightEndpointFamily (P := P) X i (fun v => (w.1 v:ℕ)) w.2.1.2 (hierarchyRemaining i \ B.1)))) =
        F' i B (taggedBinaryDegreePair M i B.1 w).1 * G i B (taggedBinaryDegreePair M i B.1 w).2 := by
    by_cases h : B.1.card = 1
    · simp [F',h]
    simp only [F',if_neg h]
    let dL := fun v => (((taggedBinaryDegreePair M i B.1 w).1)
      (wilsonBlockInsertEquiv i B.1 (wilsonBlock_not_root i B) v) : ℕ)
    let dR := fun v => (((taggedBinaryDegreePair M i B.1 w).2)
      (wilsonBlockInsertEquiv i _ (wilsonComplement_not_root i B.1) v) : ℕ)
    obtain ⟨hl,hls⟩ := hReg none (wilsonBinarySlotLabel i) dL
    obtain ⟨hr,hrs⟩ := hReg none (wilsonBinarySlotLabel i) dR
    exact congrArg₂ (· * ·)
      (wilsonBinarySlot_norm_eq r p X i (fun v => (w.1 v:ℕ)) w.2.1.1 B.1 dL
        (wilsonBinaryDegree_left_apply M i (wilsonBlock_not_root i B) w) hl hls).1
      (wilsonBinarySlot_norm_eq r p X i (fun v => (w.1 v:ℕ)) w.2.1.2 (hierarchyRemaining i \ B.1) dR
        (wilsonBinaryDegree_right_apply M i B.1 w (wilsonComplement_not_root i B.1)) hr hrs).2
  have hReindex := wilsonRetainedDegree_source_sum_le M U F' G
  have hU' (i : Fin 3) (n : Fin 3 → Fin (M+1)) (j : WilsonDegreeSplit (fun v => (n v:ℕ)) i) :=
    wilsonUpwardDegree_norm_eq r p M X i ⟨n,j⟩ (hU i ⟨n,j⟩).1 (hU i ⟨n,j⟩).2
  simp only [Fintype.card_fin, Nat.reduceAdd] at hU'
  simp_rw [hU']
  conv_lhs =>
    enter [2,n,2,i,2,j,2,2,B]
    exact hB i ⟨n,j⟩ B
  refine hReindex.trans ?_
  have hC (i : Fin 3) :
      (∑ d ∈ wilsonRetainedSlotDegrees (Option (Option (WilsonOtherSlot i))) M, U i d) ≤ Y 4 := by
    simpa only [wilsonUpwardSlot_card,Fintype.card_fin,Nat.reduceAdd] using hCap none (wilsonUpwardSlotLabel i)
  have hEq : (∑ _ : Fin 3, (Y 4 + 2 * (Y 1*Y 3))) = 3 * (Y 4 + 2 * (Y 1*Y 3)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [← hEq]
  apply Finset.sum_le_sum
  intro i _
  refine add_le_add (hC i) ?_
  rw [← taggedThird_not22_aritySum Y i]
  apply Finset.sum_le_sum
  intro B _
  by_cases h : B.1.card = 1
  · simp [F',h]
  simp only [F',if_neg h]
  let eL := wilsonBlockInsertEquiv i B.1 (wilsonBlock_not_root i B)
  let eR := wilsonBlockInsertEquiv i _ (wilsonComplement_not_root i B.1)
  have hL₁ := wilsonRetainedSlotDegrees_sum_relabel M eL
    (fun d => wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) (fun v => (d v:ℕ)))
  have hR₁ := wilsonRetainedSlotDegrees_sum_relabel M eR
    (fun d => wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel i) (fun v => (d v:ℕ)))
  unfold F G
  simp only [Function.comp_apply,eL,eR] at hL₁ hR₁
  rw [hL₁,hR₁]
  simpa only [Fintype.card_option,Fintype.card_coe] using mul_le_mul'
    (hCap (none : Option (WilsonBlockSlot B.1)) (wilsonBinarySlotLabel i))
    (hCap (none : Option (WilsonBlockSlot (hierarchyRemaining i \ B.1))) (wilsonBinarySlotLabel i))

set_option maxHeartbeats 1300000 in
theorem taggedThird_highSourceNorm_le (r : ℝ) (p M : ℕ) (X : Fin 3 → ℕ → T → T → Ω → ℂ)
    (H : Fin 3 → T → ℂ) (Y : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hReg : ∀ {I : Type} [Fintype I] (_root : I) (d : I → Fin 3) (n : I → ℕ),
      let F := wilsonSlotEndpointFamily (P := P) X d n
      Measurable F ∧ ∀ a z, F (fun j => a+z j) = F z)
    (hCap : ∀ {I : Type} [Fintype I] (_root : I) (d : I → Fin 3),
      (∑ n ∈ wilsonRetainedSlotDegrees I M,
        wilsonSlotEndpointNorm (P := P) r p X d (fun v => (n v:ℕ))) ≤ Y (Fintype.card I))
    (hU : ∀ (n : Fin 3 → ℕ) i (j : WilsonDegreeSplit n i),
      let F := wilsonUpwardEndpointFamily (P := P) X i n j.1.1 j.1.2
      let K := wilsonCompleteUpwardTerm (P := P) X H n i j
      Measurable K ∧ aritySpatialScale r 3 * endpointAnchoredNorm r p K ≤ C *
        (aritySpatialScale r 4 * endpointAnchoredNorm r p F))
    (hB : ∀ (n : Fin 3 → ℕ) i (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i),
      let F := wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1
      let G := wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)
      let K := wilsonCompleteBinaryTerm (P := P) X H n i j B
      Measurable K ∧ aritySpatialScale r 3 * endpointAnchoredNorm r p K ≤ C *
        ((aritySpatialScale r (B.1.card+1) * endpointAnchoredNorm r p F) *
          (aritySpatialScale r ((hierarchyRemaining i \ B.1).card+1) * endpointAnchoredNorm r p G))) :
    (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
      (taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ)))) ≤ C * (3*(Y 4+2*(Y 1*Y 3))) := by
  let Z := Fin 3 × Bool → T
  let U (n : Fin 3 → ℕ) (i : Fin 3) (j : WilsonDegreeSplit n i) := wilsonCompleteUpwardTerm (P := P) X H n i j
  let D (n : Fin 3 → ℕ) (i : Fin 3) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) (z : Z) :=
    if B.1.card = 1 then 0 else wilsonCompleteBinaryTerm (P := P) X H n i j B z
  have hDM (n : Fin 3 → ℕ) (i : Fin 3) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) :
      Measurable (D n i j B) := by
    by_cases h : B.1.card = 1
    · simpa only [D,if_pos h] using (measurable_const : Measurable (fun _ : Z => (0:ℂ)))
    · simpa only [D,if_neg h] using (hB n i j B).1
  have hPoint (n : Fin 3 → ℕ) :
      aritySpatialScale r 3 * endpointAnchoredNorm r p (taggedThirdHighEndpointSource4 (P := P) X H n) ≤
        ∑ i, ∑ j : WilsonDegreeSplit n i, (aritySpatialScale r 3 * endpointAnchoredNorm r p (U n i j) +
          ∑ B : WilsonEndpointSplit i, aritySpatialScale r 3 * endpointAnchoredNorm r p (D n i j B)) := by
    have hV (i : Fin 3) (j : WilsonDegreeSplit n i) : Measurable (fun z : Z => U n i j z + ∑ B, D n i j B z) :=
      (hU n i j).1.add (Finset.measurable_sum _ fun B _ => hDM n i j B)
    unfold taggedThirdHighEndpointSource4
    simp_rw [← Finset.mul_sum, ← mul_add, ← Finset.mul_sum]
    apply mul_le_mul_left'
    refine (endpointAnchoredNorm_finset_sum_le r p univ _
      (fun i _ => Finset.measurable_sum _ fun j _ => hV i j)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (endpointAnchoredNorm_finset_sum_le r p univ _ (fun j _ => hV i j)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    exact (endpointAnchoredNorm_add_le r p (hU n i j).1).trans (add_le_add_left
      (endpointAnchoredNorm_finset_sum_le r p univ _ fun B _ => hDM n i j B) _)
  have hMajor (n : Fin 3 → ℕ) (i : Fin 3) (j : WilsonDegreeSplit n i) (B : WilsonEndpointSplit i) :
    aritySpatialScale r 3 * endpointAnchoredNorm r p (D n i j B) ≤ C *
      (if B.1.card = 1 then 0 else
        (aritySpatialScale r (B.1.card+1) * endpointAnchoredNorm r p
          (wilsonLeftEndpointFamily (P := P) X i n j.1.1 B.1)) *
        (aritySpatialScale r ((hierarchyRemaining i \ B.1).card+1) * endpointAnchoredNorm r p
          (wilsonRightEndpointFamily (P := P) X i n j.1.2 (hierarchyRemaining i \ B.1)))) := by
    by_cases h : B.1.card = 1
    · simp [D,h,endpointAnchoredNorm,endpointAnchoredSlice]
    · simpa only [D,if_neg h] using (hB n i j B).2
  refine (Finset.sum_le_sum fun n _ => hPoint (fun v => (n v:ℕ))).trans ?_
  have hD := taggedThird_highDaughterNorms_le (P := P) r p M X Y hReg hCap
  refine le_trans ?_ (mul_le_mul_left' hD C)
  simp_rw [Finset.mul_sum,mul_add,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact add_le_add (hU (fun v => (n v:ℕ)) i j).2 (Finset.sum_le_sum fun B _ => hMajor _ i j B)

end PAM4D
