import PAM4D.UVAbsoluteSlotCoefficients
import PAM4D.UVGroupedEntryNorm
import PAM4D.UVGroupedCoefficient

/-!
# Uniform connected Wick count for absolute slot allocations
-/

open Function Finset Polynomial
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

private theorem uvOrderedGroupedSum_eq_retainedCounts4 {E : Type*} [AddCommMonoid E]
    (M k : ℕ) (root : Fin k) (H : ∀ j d : ℕ, UVOrderedDiagramIndex (2*j+d) k j → E) :
    (∑ b : UVOrderedGroupedCutoffDiagram M k,
      if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst b.1.2.2.2.2.1) root v then
        H b.1.1.val b.1.2.1.val b.1.2.2 else 0) =
      ∑ a ∈ uvRetainedConnectedCounts M k,
        ∑ p ∈ uvOrderedConnectedDiagrams (2*a.1+a.2) a.1 root, H a.1 a.2 p := by
  let F (a : ℕ×ℕ) := ∑ p ∈ uvOrderedConnectedDiagrams (2*a.1+a.2) a.1 root, H a.1 a.2 p
  let U := uvRetainedConnectedCounts M k
  let B := range (M+1) ×ˢ range (M+1)
  have hRows : (∑ j : Fin (M+1), ∑ d : Fin (M+1), if 2*j.val+2*d.val ≤ M then F (j.val,d.val) else 0) =
      ∑ a ∈ B, if 2*a.1+2*a.2 ≤ M then F a else 0 := by
    rw [Finset.sum_product]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ d : Fin (M+1),
      if 2*j+2*d.val ≤ M then F (j,d.val) else 0) (M+1)]
    apply sum_congr rfl
    intro j _
    exact Fin.sum_univ_eq_sum_range (fun d => if 2*j+2*d ≤ M then F (j,d) else 0) (M+1)
  have hSub : U ⊆ B := by
    rintro ⟨j,d⟩ h
    have hDegree := (mem_filter.mp h).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hOutside (a : ℕ×ℕ) (_ : a ∈ B) (hna : a ∉ U) :
      (if 2*a.1+2*a.2 ≤ M then F a else 0) = 0 := by
    rcases a with ⟨j,d⟩
    by_cases hDegree : 2*j+2*d ≤ M
    · have hMin : j < k-1 := by
        apply Nat.lt_of_not_ge
        intro hj
        exact hna (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_Ico.mpr ⟨hj,by omega⟩,mem_range.mpr (by omega)⟩,hDegree⟩)
      have hEmpty : uvOrderedConnectedDiagrams (2*j+d) j root = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro i hi
        exact (not_le_of_gt hMin) (uvOrderedConnectedDiagrams_min_pairings hi)
      simp only [F,hDegree,if_true,hEmpty,sum_empty]
    · simp only [hDegree,if_false]
  calc
    _ = ∑ j : Fin (M+1), ∑ d : Fin (M+1),
        if 2*j.val+2*d.val ≤ M then F (j.val,d.val) else 0 := uvOrderedGroupedSum_eq_rows M k root H
    _ = ∑ a ∈ B, if 2*a.1+2*a.2 ≤ M then F a else 0 := hRows
    _ = ∑ a ∈ U, if 2*a.1+2*a.2 ≤ M then F a else 0 := (sum_subset hSub hOutside).symm
    _ = _ := sum_congr rfl fun a ha => if_pos (mem_filter.mp ha).2

/-- General absolute shape sum. Each coefficient vector is kept
separate through the triangle inequality, and only the positive
diagram weights are grouped by their insertion counts. -/
def uvAbsoluteSlotShapeSum4 (M k : ℕ) (root : Fin k) (g : Fin k → ℂ) (Q : Fin k → ℂ[X])
    (D : ∀ ℓ : Fin k → ℕ, List (UVChainInsertion ℓ × UVChainInsertion ℓ) → ℝ) : ℝ :=
  ∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, ∑ a : Fin k → UVWordIndex M,
    let ℓ (v : Fin k) : ℕ := (a v).1
    letI := uvInsertionOrder ℓ
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      ‖∏ v, uvArityWordCoefficient (monomial 1 (g v)) (Q v) (r v) (a v)‖ * D ℓ p

set_option maxHeartbeats 1400000 in
/-- Bound the absolute slot sum by its connected classes, keeping a
prescribed selection of pair and bare-insertion counts. -/
theorem uvAbsoluteSlotShapeSum4_classBound_pos (M k : ℕ) (root : Fin k) (hk : 0 < k)
    {B h q : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (g : Fin k → ℂ) (Q : Fin k → ℂ[X]) (hg : ∀ v, ‖g v‖^2 ≤ h)
    (hQ : ∀ v, uvTruncatedCoefficientL1 M (Q v) ≤ q)
    (D : ∀ ℓ : Fin k → ℕ, List (UVChainInsertion ℓ × UVChainInsertion ℓ) → ℝ)
    (hD₀ : ∀ ℓ p, 0 ≤ D ℓ p)
    (hD : ∀ ℓ (w : ∀ v, Fin (ℓ v+1) → Bool) p,
      letI := uvInsertionOrder ℓ
      p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v) →
        D ℓ p ≤ B^(Fintype.card (UVChainInsertion ℓ)+k+p.length))
    (select : ℕ → ℕ → Prop) [DecidableRel select]
    (hSkip : ∀ ℓ p, ¬ select p.length (Fintype.card (UVChainInsertion ℓ)-2*p.length) → D ℓ p = 0) :
    uvAbsoluteSlotShapeSum4 M k root g Q D ≤ ∑ a ∈ uvRetainedConnectedCounts M k,
      if select a.1 a.2 then uvDiagramMajorant (4*B^2) h q k a.1 a.2 else 0 := by
  let U := UVOperatorWordWickIndex M k
  let ℓ (a : U) (v : Fin k) : ℕ := (a.1 v).1
  let C (a : U) := ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst a.2.1) root v
  let T (a : U) (r : Fin k → Fin (M+1)) :=
    ‖∏ v, uvArityWordCoefficient (monomial 1 (g v)) (Q v) (r v) (a.1 v)‖
  let W (a : U) (r : Fin k → Fin (M+1)) := if C a then T a r * D (ℓ a) a.2.1 else 0
  let keep (a : U) := 2*a.2.1.length + 2*((∑ v, ((a.1 v).1.val+1))-2*a.2.1.length) ≤ M
  have hWick (a : U) :
      (∑ v, (uvGaussianPositions (a.1 v).2).card) = 2*a.2.1.length := by
    letI := uvInsertionOrder (ℓ a)
    have hLen := diagramWickMatchingLists_length a.2.2
    rw [uvOrderedFamilyGaussianPositions_card4] at hLen
    exact hLen.symm
  have hZero (a : U) (ha : ¬keep a) (r : Fin k → Fin (M+1))
      (hr : r ∈ wilsonRetainedSlotDegrees (Fin k) M) : T a r = 0 := by
    have hDCount := uvOrderedFamilyGaussian_bare_card4 (ℓ a) (fun v => (a.1 v).2)
    rw [hWick a,Fintype.card_sigma] at hDCount
    simp only [Fintype.card_fin] at hDCount
    have hAll : M < ∑ v, ((uvGaussianPositions (a.1 v).2).card + 2*uvBareVertexCount (a.1 v).1 (a.1 v).2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hWick a]
      dsimp only [keep] at ha
      dsimp only [ℓ] at hDCount
      omega
    unfold T
    rw [uvArityAbsoluteSlotCoefficient_zero_of_cutoff M _ _ a.1 r hr hAll,norm_zero]
  have hRep : uvAbsoluteSlotShapeSum4 M k root g Q D =
      ∑ a : U, ∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, W a r := by
    unfold uvAbsoluteSlotShapeSum4
    rw [sum_comm (s := (Finset.univ : Finset U))]
    apply sum_congr rfl
    intro r _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro a _
    rw [sum_filter, ← Finset.sum_attach]
    rfl
  have hCut : (∑ a : U, ∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, W a r) =
      ∑ a : UVOperatorWordWickCutoffIndex M k, ∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, W a.1 r := by
    change _ = ∑ a : {x : U // keep x}, _
    rw [← Finset.subtype_univ keep]
    rw [Finset.sum_subtype_eq_sum_filter (f := fun a : U => ∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, W a r)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    have hNo : ¬keep a := fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact Finset.sum_eq_zero fun r hr => by simp only [W, hZero a hNo r hr, zero_mul, ite_self]
  let H (ℓ : Fin k → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :=
    if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v then
      (h^p.length*q^(Fintype.card (UVChainInsertion ℓ)-2*p.length))*D ℓ p else 0
  have hBound (a : UVOperatorWordWickCutoffIndex M k) :
      (∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, W a.1 r) ≤ H (ℓ a.1) a.1.2.1 := by
    by_cases hC : C a.1
    · change _ ≤ if C a.1 then _ else _
      rw [if_pos hC]
      simp only [W,if_pos hC,← Finset.sum_mul]
      letI := uvInsertionOrder (ℓ a.1)
      exact mul_le_mul_of_nonneg_right
        (uvArityAbsoluteSlotCoefficientSum_le M g Q hg hQ a.1.1 a.1.2.1 a.1.2.2) (hD₀ _ _)
    · change _ ≤ if C a.1 then _ else _
      simp only [W,if_neg hC,sum_const_zero,le_refl]
  have hGrouped := uvOperatorWordWick_sum_eq_grouped M k H
  let F (j d : ℕ) (a : UVOrderedDiagramIndex (2*j+d) k j) := (h^j*q^d)*D a.1.1 a.2.2.1
  have hRowShape (a : UVOrderedGroupedCutoffDiagram M k) :
      H a.1.2.2.1.1 a.1.2.2.2.2.1 =
        if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst a.1.2.2.2.2.1) root v then
          F a.1.1.val a.1.2.1.val a.1.2.2 else 0 := by
    letI := uvInsertionOrder a.1.2.2.1.1
    have hp := diagramWickMatchingLists_length a.1.2.2.2.2.2
    have hs := (mem_powersetCard.mp a.1.2.2.2.1.2).2
    have hLen : a.1.2.2.2.2.1.length = a.1.1.val := by omega
    have hSize : Fintype.card (UVChainInsertion a.1.2.2.1.1)-2*a.1.1.val = a.1.2.1.val := by
      rw [uvOrderedChainLengths_insertion_card a.1.2.2.1,Nat.add_sub_cancel_left]
    simp only [H,F,hLen,hSize]
  have hRow (a : ℕ×ℕ) (ha : a ∈ uvRetainedConnectedCounts M k) :
      (∑ p ∈ uvOrderedConnectedDiagrams (2*a.1+a.2) a.1 root, F a.1 a.2 p) ≤
        if select a.1 a.2 then uvDiagramMajorant (4*B^2) h q k a.1 a.2 else 0 := by
    by_cases hsel : select a.1 a.2
    swap
    · rw [if_neg hsel]
      apply le_of_eq (Finset.sum_eq_zero ?_)
      intro p _
      letI := uvInsertionOrder p.1.1
      have hP := diagramWickMatchingLists_length p.2.2.2
      have hS := (mem_powersetCard.mp p.2.1.2).2
      have hLen : p.2.2.1.length = a.1 := by omega
      have hSize : Fintype.card (UVChainInsertion p.1.1) - 2*p.2.2.1.length = a.2 := by
        rw [uvOrderedChainLengths_insertion_card p.1, hLen, Nat.add_sub_cancel_left]
      have hD₁ : D p.1.1 p.2.2.1 = 0 := hSkip _ _ (by rw [hSize,hLen]; exact hsel)
      simp only [F,hD₁,mul_zero]
    rw [if_pos hsel]
    by_cases hn : 0 < 2*a.1+a.2
    swap
    · have hEmpty : uvOrderedConnectedDiagrams (2*a.1+a.2) a.1 root = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro i _
        have hSize : 0 < Fintype.card (UVChainInsertion i.1.1) := Fintype.card_pos_iff.mpr ⟨⟨root,0⟩⟩
        rw [uvOrderedChainLengths_insertion_card i.1] at hSize
        exact hn hSize
      rw [hEmpty,Finset.sum_empty]
      unfold uvDiagramMajorant
      have hC : 0 ≤ 4*B^2 := by positivity
      exact mul_nonneg (mul_nonneg (pow_nonneg hC _) (uvGaussianMajorant_nonneg _ hh _))
        (pow_nonneg (mul_nonneg hC hq) _)
    apply uvOrderedDiagramClass_bound hB hh hq hn hk
    intro p hp
    letI := uvInsertionOrder p.1.1
    have hP := diagramWickMatchingLists_length p.2.2.2
    have hS := (mem_powersetCard.mp p.2.1.2).2
    have hLen : p.2.2.1.length = a.1 := by omega
    let w := uvChainWordOfGaussianPositions p.1.1 p.2.1.1
    have hSelected : uvOrderedFamilyGaussianPositions p.1.1 w = p.2.1.1 := by
      ext v
      simp [w,uvOrderedFamilyGaussianPositions,uvChainWordOfGaussianPositions]
    have hMem : p.2.2.1 ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions p.1.1 w)).filter
        (fun q => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst q) root v) := by
      rw [hSelected]
      exact mem_filter.mpr ⟨p.2.2.2,(mem_filter.mp hp).2⟩
    have hBound := hD p.1.1 w _ hMem
    rw [uvOrderedChainLengths_insertion_card p.1,hLen] at hBound
    exact (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq (by ring)
  calc
    _ = ∑ a : U, ∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, W a r := hRep
    _ = ∑ a : UVOperatorWordWickCutoffIndex M k, ∑ r ∈ wilsonRetainedSlotDegrees (Fin k) M, W a.1 r := hCut
    _ ≤ ∑ a : UVOperatorWordWickCutoffIndex M k, H (ℓ a.1) a.1.2.1 := sum_le_sum fun a _ => hBound a
    _ = ∑ a : UVOrderedGroupedCutoffDiagram M k, H a.1.2.2.1.1 a.1.2.2.2.2.1 := hGrouped
    _ = ∑ a : UVOrderedGroupedCutoffDiagram M k,
        if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst a.1.2.2.2.2.1) root v then
          F a.1.1.val a.1.2.1.val a.1.2.2 else 0 := sum_congr rfl fun a _ => hRowShape a
    _ = ∑ a ∈ uvRetainedConnectedCounts M k,
        ∑ p ∈ uvOrderedConnectedDiagrams (2*a.1+a.2) a.1 root, F a.1 a.2 p :=
      uvOrderedGroupedSum_eq_retainedCounts4 M k root F
    _ ≤ ∑ a ∈ uvRetainedConnectedCounts M k,
        if select a.1 a.2 then uvDiagramMajorant (4*B^2) h q k a.1 a.2 else 0 :=
      sum_le_sum hRow

theorem uvAbsoluteSlotShapeSum4_classBound (M k : ℕ) (root : Fin k) (hk : 2 ≤ k)
    {B h q : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (g : Fin k → ℂ) (Q : Fin k → ℂ[X]) (hg : ∀ v, ‖g v‖^2 ≤ h)
    (hQ : ∀ v, uvTruncatedCoefficientL1 M (Q v) ≤ q)
    (D : ∀ ℓ : Fin k → ℕ, List (UVChainInsertion ℓ × UVChainInsertion ℓ) → ℝ)
    (hD₀ : ∀ ℓ p, 0 ≤ D ℓ p)
    (hD : ∀ ℓ (w : ∀ v, Fin (ℓ v+1) → Bool) p,
      letI := uvInsertionOrder ℓ
      p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v) →
        D ℓ p ≤ B^(Fintype.card (UVChainInsertion ℓ)+k+p.length))
    (select : ℕ → ℕ → Prop) [DecidableRel select]
    (hSkip : ∀ ℓ p, ¬ select p.length (Fintype.card (UVChainInsertion ℓ)-2*p.length) → D ℓ p = 0) :
    uvAbsoluteSlotShapeSum4 M k root g Q D ≤ ∑ a ∈ uvRetainedConnectedCounts M k,
      if select a.1 a.2 then uvDiagramMajorant (4*B^2) h q k a.1 a.2 else 0 :=
  uvAbsoluteSlotShapeSum4_classBound_pos M k root (by omega) hB hh hq g Q hg hQ D hD₀ hD select hSkip

/-- The ultraviolet factorial bound with separate slot couplings and
bare polynomials. -/
theorem uvAbsoluteSlotShapeSum4_bound (M k : ℕ) (root : Fin k) (hk : 2 ≤ k)
    {B h q : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (g : Fin k → ℂ) (Q : Fin k → ℂ[X]) (hg : ∀ v, ‖g v‖^2 ≤ h)
    (hQ : ∀ v, uvTruncatedCoefficientL1 M (Q v) ≤ q)
    (D : ∀ ℓ : Fin k → ℕ, List (UVChainInsertion ℓ × UVChainInsertion ℓ) → ℝ)
    (hD₀ : ∀ ℓ p, 0 ≤ D ℓ p)
    (hD : ∀ ℓ (w : ∀ v, Fin (ℓ v+1) → Bool) p,
      letI := uvInsertionOrder ℓ
      p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v) →
        D ℓ p ≤ B^(Fintype.card (UVChainInsertion ℓ)+k+p.length))
    (hSmall : (4*B^2)^2*((M:ℝ)+1)*h ≤ 1/2) (hBare : (4*B^2)*q ≤ 1/2) :
    uvAbsoluteSlotShapeSum4 M k root g Q D ≤ (8*(4*B^2)^4)^k*(k.factorial:ℝ)*h^(k-1) := by
  have h := uvAbsoluteSlotShapeSum4_classBound M k root hk hB hh hq g Q hg hQ D hD₀ hD
    (fun _ _ ↦ True) (fun _ _ hfalse ↦ (hfalse trivial).elim)
  simp only [if_true] at h
  exact h.trans (uvRetainedConnectedCounts_majorant (by nlinarith) hh hq hk hSmall hBare)

end PAM4D
