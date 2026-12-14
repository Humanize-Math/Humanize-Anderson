import PAM4D.UVOrderedCutoffReindex
import PAM4D.UVContinuousCoefficient

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical Polynomial ContinuousMap

noncomputable section

namespace PAM4D

private theorem uvOrderedGrouped_pair_length {N k : ℕ} (a : UVOrderedGroupedCutoffDiagram N k) :
    a.1.2.2.2.2.1.length = a.1.1.val := by
  have hs := (mem_powersetCard.mp a.1.2.2.2.1.2).2
  letI := uvInsertionOrder a.1.2.2.1.1
  have hp := diagramWickMatchingLists_length a.1.2.2.2.2.2
  omega

private theorem uvInsertion_card_eq_lengths {k : ℕ} (ℓ : Fin k → ℕ) :
    Fintype.card (UVChainInsertion ℓ) = ∑ v, (ℓ v + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

set_option maxHeartbeats 600000 in
/-- Group the exact common-degree Wick sum by its actual numbers of pairs
    and bare insertions. Terms outside the total-degree cutoff vanish
    before the change of index. -/
theorem uvCommonDegree_word_sum_eq_grouped (N k n : ℕ) (hn : n ≤ N) (root : Fin k)
    {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (F : ∀ ℓ : Fin k → ℕ, List (UVChainInsertion ℓ × UVChainInsertion ℓ) → ℂ) :
    (∑ a : Fin k → UVWordIndex N,
      (∏ v, G ^ (uvGaussianPositions (a v).2).card * (-Q) ^ uvBareVertexCount (a v).1 (a v).2).coeff n *
        (let ℓ (v : Fin k) := ((a v).1 : ℕ)
         letI := uvInsertionOrder ℓ
         ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))).filter
             (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
           F ℓ p)) =
      ∑ b : UVOrderedGroupedCutoffDiagram N k,
        if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst b.1.2.2.2.2.1) root v then
          (G ^ (2 * b.1.1.val) * (-Q) ^ b.1.2.1.val).coeff n * F b.1.2.2.1.1 b.1.2.2.2.2.1
        else 0 := by
  let E (ℓ : Fin k → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :=
    if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v then
      (G ^ (2 * p.length) * (-Q) ^ (Fintype.card (UVChainInsertion ℓ) - 2 * p.length)).coeff n * F ℓ p
    else 0
  let U := UVOperatorWordWickIndex N k
  let L (a : U) (v : Fin k) := ((a.1 v).1 : ℕ)
  let H (a : U) := E (L a) a.2.1
  calc
    _ = ∑ a : U, H a := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro a ha
      let ℓ (v : Fin k) := ((a v).1 : ℕ)
      letI := uvInsertionOrder ℓ
      let s := diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))
      let C (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :=
        ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v
      let c := (∏ v, G ^ (uvGaussianPositions (a v).2).card * (-Q) ^ uvBareVertexCount (a v).1 (a v).2).coeff n
      change c * (∑ p ∈ s.filter C, F ℓ p) = ∑ p : ↥s, E ℓ p.1
      rw [mul_sum, sum_filter, ← Finset.sum_attach]
      apply sum_congr rfl
      intro p hp
      unfold E
      have hC : c = (G ^ (2 * p.1.length) * (-Q) ^ (Fintype.card (UVChainInsertion ℓ) - 2 * p.1.length)).coeff n :=
        congrArg (fun q : ℂ[X] => q.coeff n) (uvOrderedWickWord_scalar_product G Q ℓ (fun v => (a v).2) p.2)
      change (if C p.1 then c * F ℓ p.1 else 0) = _
      rw [hC]
    _ = ∑ a : UVOperatorWordWickCutoffIndex N k, H a.1 := by
      let pred (a : U) :=
        2 * a.2.1.length + 2 * ((∑ v, (L a v + 1)) - 2 * a.2.1.length) ≤ N
      change _ = ∑ a : {a : U // pred a}, H a.1
      rw [← Finset.subtype_univ pred, Finset.sum_subtype_eq_sum_filter]
      symm
      apply sum_subset (filter_subset _ _)
      intro a _ ha
      have hNot : ¬pred a := fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hNeg : VanishesBelow 2 (-Q) := by
        intro d hd
        rw [coeff_neg, hQ d hd, neg_zero]
      have hLower : N < 2 * a.2.1.length + 2 * (Fintype.card (UVChainInsertion (L a)) - 2 * a.2.1.length) := by
        rw [uvInsertion_card_eq_lengths]
        exact Nat.lt_of_not_ge hNot
      have hV := (hG.pow (2 * a.2.1.length)).mul
        (hNeg.pow (Fintype.card (UVChainInsertion (L a)) - 2 * a.2.1.length))
      have hZero := hV n (by simpa only [Nat.mul_one, Nat.mul_comm 2] using hn.trans_lt hLower)
      simp only [H, E, hZero, zero_mul, ite_self]
    _ = ∑ b : UVOrderedGroupedCutoffDiagram N k, E b.1.2.2.1.1 b.1.2.2.2.2.1 :=
      uvOperatorWordWick_sum_eq_grouped N k E
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      have hp := uvOrderedGrouped_pair_length b
      have hd : Fintype.card (UVChainInsertion b.1.2.2.1.1) - 2 * b.1.1.val = b.1.2.1.val := by
        rw [uvOrderedChainLengths_insertion_card b.1.2.2.1, Nat.add_sub_cancel_left]
      simp only [E, hp, hd]

/-- Sum a grouped cutoff profile over fixed-count connected classes, so each
    row can be estimated with the corresponding diagram-class bound. -/
theorem uvOrderedGroupedSum_eq_rows {E : Type*} [AddCommMonoid E] (N k : ℕ) (root : Fin k)
    (H : ∀ j d : ℕ, UVOrderedDiagramIndex (2 * j + d) k j → E) :
    (∑ b : UVOrderedGroupedCutoffDiagram N k,
      if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst b.1.2.2.2.2.1) root v then
        H b.1.1.val b.1.2.1.val b.1.2.2 else 0) =
      ∑ j : Fin (N + 1), ∑ d : Fin (N + 1),
        if 2 * j.val + 2 * d.val ≤ N then
          ∑ i ∈ uvOrderedConnectedDiagrams (2 * j.val + d.val) j.val root, H j.val d.val i
        else 0 := by
  let A := Σ j : Fin (N + 1), Σ d : Fin (N + 1), UVOrderedDiagramIndex (2 * j.val + d.val) k j.val
  let P (a : A) := 2 * a.1.val + 2 * a.2.1.val ≤ N
  let T (a : A) := if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst a.2.2.2.2.1) root v then
    H a.1.val a.2.1.val a.2.2 else 0
  change (∑ a : {a : A // P a}, T a.1) = _
  rw [← Finset.subtype_univ P, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro j hj
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro d hd
  dsimp only [P,T]
  by_cases h : 2 * j.val + 2 * d.val ≤ N
  · simp only [if_pos h, uvOrderedConnectedDiagrams, Finset.sum_filter]
  · simp only [if_neg h, sum_const_zero]

variable {L : ℝ} [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Sum the actual polynomial-operator cumulants over the degree allocations. -/
def uvArityRetainedWhiteEntry4 {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
    (G Q : ℂ[X]) (M n : ℕ) (A : Ω → C(PAMTorus L, ℂ))
    (ζ : Fin (k * 2 - 1) → PAMTorus L) : ℂ :=
  ∑ r ∈ uvDegreeAllocations (Fin k) n,
    uvOrderedCumulant P (fun v ω => uvAritySmoothedCoefficient4 hδ hu huRe m G Q M (r v)
      (A ω) (uvArityRightHeatProfile4 hδ (uvArityEndpointAt root ord ζ (v,true)))
      (uvArityEndpointAt root ord ζ (v,false)))

/-- The connected diagrams at fixed counts give the actual retained coefficient. -/
def uvArityGroupedWhiteEntry4 (u m : ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ) {k : ℕ}
    (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
    (G Q : ℂ[X]) (M n : ℕ) (ζ : Fin (k * 2 - 1) → PAMTorus L) : ℂ :=
  ∑ b : UVOrderedGroupedCutoffDiagram M k,
    if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst b.1.2.2.2.2.1) root.1 v then
      (G ^ (2 * b.1.1.val) * (-Q) ^ b.1.2.1.val).coeff n *
        uvArityOrderedPhysicalDiagram4 u m δ φ root ord b.1.2.2.1.1 b.1.2.2.2.2.1 ζ
    else 0

set_option maxHeartbeats 600000 in
/-- The actual smooth mollified white-noise coefficient has the grouped
    Wick profile in the same exterior labeling as the counted norm bound. -/
theorem uvAritySmoothedCoefficient_totalDegree_grouped_of_whiteNoise {L : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
    {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) (N : ℕ) :
    ∃ (B : ℝ) (hφM : Measurable (torusRealMollifier L φ))
      (hSup : ∀ a, |torusRealMollifier L φ a| ≤ B) (A : Ω → C(PAMTorus L, ℂ)),
      Measurable (Function.uncurry fun a ω => A ω a) ∧
      (∀ a, (fun ω => A ω a) =ᵐ[P] fun ω => (W.evaluate (mollifierNoiseTest hφM hSup a) ω : ℂ)) ∧
      ∀ n ≤ N, ∀ ζ : Fin (k * 2 - 1) → PAMTorus L,
        uvArityRetainedWhiteEntry4 (P := P) hu huRe m hδ root ord G Q N n A ζ =
          uvArityGroupedWhiteEntry4 u m δ φ root ord G Q N n ζ := by
  obtain ⟨R,hR,hSupport⟩ := hc.exists_pos_le_norm
  obtain ⟨B,hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hSup (x : Coordinates 4) (hx : R < ‖x‖) : φ x = 0 := hSupport x hx.le
  have hBound (x : Coordinates 4) : |φ x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  obtain ⟨ξ,hξ,hVersion,hξContinuous⟩ := exists_continuous_periodizedWhiteNoise hL hR.le W hφ hc hSup hBound
  let A (ω : Ω) : C(PAMTorus L, ℂ) :=
    ⟨fun a => (ξ a ω : ℂ), Complex.continuous_ofReal.comp (hξContinuous ω)⟩
  have hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ) := .of_forall fun _ _ => rfl
  let hφM := torusRealMollifier_measurable hL hR.le hφ.continuous.measurable hSup
  let hFullSup := torusRealMollifier_abs_le hL hR.le hSup hBound
  refine ⟨_,hφM,hFullSup,A,Complex.continuous_ofReal.measurable.comp hξ,
    fun a => (hVersion a).mono fun _ h => congrArg Complex.ofReal h, fun n hn ζ => ?_⟩
  let F (ℓ : Fin k → ℕ) (p : List (UVChainInsertion ℓ × UVChainInsertion ℓ)) :=
    uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p ζ
  have hFirst := uvAritySmoothedCoefficient_totalDegree_orderedAnchored hL W hφ.continuous hc
      hφM hFullSup ξ hξ hVersion A hA hu huRe m hδ root ord ζ
      (fun v => uvArityRightHeatProfile4 hδ (uvArityEndpointAt root ord ζ (v,true))) (fun _ _ => rfl)
      (fun _ => hG) (fun _ => hQ) (fun _ => N) n
  refine hFirst.trans (Eq.trans ?_ (uvCommonDegree_word_sum_eq_grouped N k n hn root.1 hG hQ F))
  apply sum_congr
  · ext a
    simp only [mem_univ]
  · intro a ha
    congr 1
    dsimp only
    refine sum_congr ?_ (fun _ _ => rfl)
    let ℓ (v : Fin k) := ((a v).1 : ℕ)
    letI := uvInsertionOrder ℓ
    let I := List (UVChainInsertion ℓ × UVChainInsertion ℓ)
    let s := diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))
    let C (D : DecidableEq (Fin k)) (p : I) := ∀ v, UVReach
      (@diagramWickProjectedEdges (UVChainInsertion ℓ) (Fin k) D Sigma.fst p) root.1 v
    have hFilt (D₁ D₂ : DecidableEq (Fin k)) (d₁ : DecidablePred (C D₁)) (d₂ : DecidablePred (C D₂)) :
        @Finset.filter I (C D₁) d₁ s = @Finset.filter I (C D₂) d₂ s := by
      cases Subsingleton.elim D₁ D₂
      cases Subsingleton.elim d₁ d₂
      rfl
    exact hFilt (Classical.decEq _) (instDecidableEqFin k) _ _

end PAM4D
