import PAM4D.WilsonPhysicalProjectedMeanSource

/-!
# Retained degree grouping in the complementary mean equation
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
local instance (priority := 2000) : DecidableEq (Fin 1) := Classical.decEq _
local notation "T" => PAMTorus L

theorem wilsonMeanUpwardDegree_projected_eq (r : ℝ) (p M : ℕ) (τ : ℝ)
    (X : Fin 1 → ℕ → T → T → Ω → ℂ) (i : Fin 1) (w : TaggedBinaryDegreeIndex M i) :
    wilsonProjectedEndpointNorm (wilsonMeanUpwardOrder i) r p τ
      (wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (w.1 v : ℕ)) w.2.1.1 w.2.1.2) =
    wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) r p τ
      (wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i ∘ wilsonMeanUpwardSlotOrder i)
        (fun v ↦ (wilsonUpwardDegreeMap M i w (wilsonMeanUpwardSlotOrder i v) : ℕ))) := by
  let e := wilsonCanonicalEndpointOrder 2 (by decide)
  let f := (Equiv.prodCongr (wilsonMeanUpwardSlotOrder i) (Equiv.refl Bool)).trans (wilsonUpwardEndpointIndex i)
  let F := wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (w.1 v : ℕ)) w.2.1.1 w.2.1.2
  let G := wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i ∘ wilsonMeanUpwardSlotOrder i)
    (fun v ↦ (wilsonUpwardDegreeMap M i w (wilsonMeanUpwardSlotOrder i v) : ℕ))
  have h : F = fun z ↦ G (z ∘ f) := by
    funext z
    let d := wilsonUpwardSlotLabel i
    let a (j : Option (Option (WilsonOtherSlot i))) := (wilsonUpwardDegreeMap M i w j : ℕ)
    have hF : F z = wilsonSlotEndpointFamily (P := P) X d a (z ∘ wilsonUpwardEndpointIndex i) := by
      unfold F wilsonUpwardEndpointFamily wilsonSlotEndpointFamily
      congr 1
      funext j
      rcases j with (_ | _ | j) <;> rfl
    have hEq : G (z ∘ f) = wilsonSlotEndpointFamily (P := P) X d a (z ∘ wilsonUpwardEndpointIndex i) := by
      change wilsonSlotEndpointFamily (P := P) X (d ∘ wilsonMeanUpwardSlotOrder i) (a ∘ wilsonMeanUpwardSlotOrder i)
        (z ∘ f) = _
      rw [wilsonSlotEndpointFamily_reindex]
      apply congrArg (wilsonSlotEndpointFamily (P := P) X d a)
      funext j
      rcases j with ⟨j,b⟩
      simp [f]
    exact hF.trans hEq.symm
  change wilsonProjectedEndpointNorm (e.trans f) r p τ F = _
  rw [h, wilsonProjectedEndpointNorm_comp]


set_option maxHeartbeats 1600000 in
theorem wilsonRetainedProjectedMeanDaughterNorms_le (r τ : ℝ) (p N : ℕ) (X : Fin 1 → ℕ → T → T → Ω → ℂ)
    (X₁ Y₂ : ℝ≥0∞)
    (hReg : ∀ {I : Type} [Fintype I] (_root : I) (d : I → Fin 1) (n : I → ℕ),
      let F := wilsonSlotEndpointFamily (P := P) X d n
      Measurable F ∧ ∀ a z, F (fun j ↦ a + z j) = F z)
    (hCap : ∀ {I : Type} [Fintype I] (_root : I) (d : I → Fin 1), Fintype.card I = 1 →
      (∑ n ∈ wilsonRetainedSlotDegrees I N,
        wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ≤ X₁)
    (hProjCap : ∀ d : Fin 2 → Fin 1, (∑ n ∈ wilsonRetainedSlotDegrees (Fin 2) N,
      wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) r p τ
        (wilsonSlotEndpointFamily (P := P) X d (fun v ↦ (n v : ℕ)))) ≤ Y₂) :
    let V := Fin 1
    (∑ n ∈ wilsonRetainedSlotDegrees V N, ∑ i, ∑ j : WilsonDegreeSplit (fun v ↦ (n v : ℕ)) i,
      (wilsonProjectedEndpointNorm (wilsonMeanUpwardOrder i) r p τ
        (wilsonUpwardEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 j.1.2) +
        ∑ B : WilsonEndpointSplit i,
          (aritySpatialScale r (B.1.card + 1) * endpointAnchoredNorm r p
            (wilsonLeftEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.1 B.1)) *
          (aritySpatialScale r ((hierarchyRemaining i \ B.1).card + 1) * endpointAnchoredNorm r p
            (wilsonRightEndpointFamily (P := P) X i (fun v ↦ (n v : ℕ)) j.1.2 (hierarchyRemaining i \ B.1))))) ≤
    Y₂ + X₁ * X₁ := by
  intro V
  let U (i : V) (d : Option (Option (WilsonOtherSlot i)) → Fin (N + 1)) :=
    wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) r p τ
      (wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i ∘ wilsonMeanUpwardSlotOrder i)
        (fun v ↦ (d (wilsonMeanUpwardSlotOrder i v) : ℕ)))
  let F (i : V) (B : WilsonEndpointSplit i) (d : ↥(insert i B.1) → Fin (N + 1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel (A := B.1) i)
      (fun v ↦ (d (wilsonBlockInsertEquiv i B.1 (wilsonBlock_not_root i B) v) : ℕ))
  let G (i : V) (B : WilsonEndpointSplit i) (d : ↥(insert i (hierarchyRemaining i \ B.1)) → Fin (N + 1)) :=
    wilsonSlotEndpointNorm (P := P) r p X (wilsonBinarySlotLabel (A := hierarchyRemaining i \ B.1) i)
      (fun v ↦ (d (wilsonBlockInsertEquiv i (hierarchyRemaining i \ B.1) (wilsonComplement_not_root i B.1) v) : ℕ))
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
      (wilsonProjectedEndpointNorm (wilsonMeanUpwardOrder i) r p τ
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
    exact congrArg₂ (· + ·) (wilsonMeanUpwardDegree_projected_eq r p N τ X i ⟨n,j⟩)
      (Finset.sum_congr rfl fun B _ ↦ hB i ⟨n,j⟩ B)
  rw [hMatch]
  refine (wilsonRetainedDegree_source_sum_le N U F G).trans ?_
  rw [Fin.sum_univ_one]
  let i : Fin 1 := 0
  have hU' : (∑ d ∈ wilsonRetainedSlotDegrees (Option (Option (WilsonOtherSlot i))) N, U i d) ≤ Y₂ := by
    have h := wilsonRetainedSlotDegrees_sum_relabel N (wilsonMeanUpwardSlotOrder i)
      (fun a ↦ wilsonProjectedEndpointNorm (wilsonCanonicalEndpointOrder 2 (by decide)) r p τ
        (wilsonSlotEndpointFamily (P := P) X (wilsonUpwardSlotLabel i ∘ wilsonMeanUpwardSlotOrder i)
          (fun v ↦ (a v : ℕ))))
    change _ = _ at h
    exact h.le.trans (hProjCap _)
  refine add_le_add hU' ?_
  have hRemain : hierarchyRemaining i = ∅ := by
    ext j
    simp [hierarchyRemaining, Subsingleton.elim j i]
  have hB₀ (B : WilsonEndpointSplit i) : B.1 = ∅ := by
    have h := mem_powerset.mp B.2
    exact Finset.subset_empty.mp (h.trans hRemain.le)
  have hCardL (B : WilsonEndpointSplit i) : Fintype.card (Option (WilsonBlockSlot B.1)) = 1 := by
    simp [hB₀ B]
  have hCardR (B : WilsonEndpointSplit i) : Fintype.card (Option (WilsonBlockSlot (hierarchyRemaining i \ B.1))) = 1 := by
    have h : hierarchyRemaining i \ B.1 = ∅ := Finset.subset_empty.mp (Finset.sdiff_subset.trans hRemain.le)
    simp [h]
  have hCard : Fintype.card (WilsonEndpointSplit i) = 1 := by
    change Fintype.card {b // b ∈ (hierarchyRemaining i).powerset} = _
    rw [Fintype.card_coe, hRemain]
    decide
  calc
    _ ≤ ∑ B : WilsonEndpointSplit i, X₁ * X₁ := Finset.sum_le_sum fun B _ ↦ ?_
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hCard, one_nsmul]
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
  have hL := hCap (none : Option (WilsonBlockSlot B.1)) (wilsonBinarySlotLabel i) (hCardL B)
  have hR := hCap (none : Option (WilsonBlockSlot (hierarchyRemaining i \ B.1))) (wilsonBinarySlotLabel i) (hCardR B)
  simpa only [Fintype.card_option, Fintype.card_coe] using mul_le_mul' hL hR

end PAM4D
