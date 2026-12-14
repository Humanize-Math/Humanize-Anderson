import PAM4D.UVBareEntryMass

/-! The single retained bare class is the smoothed unit diagonal. -/

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical ENNReal Polynomial

noncomputable section

namespace PAM4D

private def bareEntryLengths : UVOrderedChainLengths 1 1 := ⟨fun _ => 0, by simp⟩

private def bareEntryGaussian : UVOrderedGaussianWords bareEntryLengths 0 :=
  ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, by simp⟩⟩

private def bareEntryDiagram : UVOrderedDiagramIndex 1 1 0 :=
  ⟨bareEntryLengths, bareEntryGaussian, ⟨[], by simp [bareEntryGaussian, diagramWickMatchingLists]⟩⟩

private theorem bareEntryDiagram_mem (root : Fin 1) :
    bareEntryDiagram ∈ uvOrderedConnectedDiagrams 1 0 root := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun v => ?_⟩
  have hv : v = root := Subsingleton.elim _ _
  rw [hv]
  exact UVReach.root

private theorem bareEntryDiagram_unique (i : UVOrderedDiagramIndex 1 1 0) : i = bareEntryDiagram := by
  have h : Fintype.card (UVOrderedDiagramIndex 1 1 0) = 1 := by
    rw [uvOrderedDiagramIndex_card (by norm_num) (by norm_num)]
    simp
  exact ((Fintype.card_le_one_iff_subsingleton.mp h.le).elim i bareEntryDiagram)

theorem uvOrderedBareEntryClass_diagonal {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : Fin 1 × Bool) (ord : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ root}) (ζ : Fin 1 → PAMTorus L) :
    uvOrderedUVClass4 u m δ φ root ord 0 1 ζ = physicalUVDiagonal4 L δ (ζ 0) := by
  let ℓ : Fin 1 → ℕ := fun _ => 0
  let w (v : Fin 1) (_ : Fin (ℓ v + 1)) := true
  let x := uvArityEndpointAt root ord ζ (0, false)
  let y := uvArityEndpointAt root ord ζ (0, true)
  have hWord := uvArityConnectedPhysicalWord4_eq_orderedAnchored hL hu huRe m hδ hφ hc root ord ζ ℓ w
    (uvInsertionOrder ℓ)
  have hGaussian : uvOrderedFamilyGaussianPositions ℓ w = ∅ := by
    simp [uvOrderedFamilyGaussianPositions, w]
  letI := uvInsertionOrder ℓ
  have hMatch : diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w) = {[]} := by
    rw [hGaussian, diagramWickMatchingLists]
    simp
  have hReach : ∀ v : Fin 1, UVReach (diagramWickProjectedEdges
      (Sigma.fst : UVChainInsertion ℓ → Fin 1) []) root.1 v := by
    intro v
    rw [Subsingleton.elim v root.1]
    exact UVReach.root
  have hClass : uvOrderedUVClass4 u m δ φ root ord 0 1 ζ =
      uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ [] ζ := by
    unfold uvOrderedUVClass4
    rw [sum_eq_single_of_mem bareEntryDiagram (bareEntryDiagram_mem root.1)]
    · rfl
    · intro i _ hi
      exact (hi (bareEntryDiagram_unique i)).elim
  have hEq : uvArityConnectedPhysicalWord4 u (fun _ => m) δ
      (fun v => uvArityEndpointAt root ord ζ (v, false)) (fun v => uvArityEndpointAt root ord ζ (v, true))
      φ root.1 ℓ w (uvInsertionOrder ℓ) =
        uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ [] ζ := by
    simp only [hMatch, filter_singleton] at hWord
    split_ifs at hWord with h
    · simpa only [sum_singleton] using hWord
    · exact (h hReach).elim
  rw [hClass, ← hEq]
  let F (a : PAMTorus L) := (compactTorusHeat4 L δ (x - a) : ℂ) * (compactTorusHeat4 L δ (y - a) : ℂ)
  have hInt : (∫ q : Fin 1 → Fin 1 → PAMTorus L,
      (compactTorusHeat4 L δ (x - q 0 0) : ℂ) * (compactTorusHeat4 L δ (y - q 0 0) : ℂ)) =
      ∫ a : PAMTorus L, (compactTorusHeat4 L δ (x - a) : ℂ) * (compactTorusHeat4 L δ (y - a) : ℂ) :=
    ((volume_preserving_funUnique (Fin 1) (Fin 1 → PAMTorus L)).integral_comp' (fun q => F (q 0))).trans
      ((volume_preserving_funUnique (Fin 1) (PAMTorus L)).integral_comp' F)
  simp only [uvArityConnectedPhysicalWord4, hMatch, filter_singleton]
  split_ifs with h <;> try exact (h hReach).elim
  simp only [sum_singleton, List.map_nil, List.prod_nil, mul_one, Fin.prod_univ_one,
    uvPhysicalChainHeatAmplitude4, ℓ, Fin.prod_univ_zero, Fin.last_zero]
  change (∫ q : Fin 1 → Fin 1 → PAMTorus L,
      (compactTorusHeat4 L δ (x - q 0 0) : ℂ) * (compactTorusHeat4 L δ (y - q 0 0) : ℂ)) =
    physicalUVDiagonal4 L δ (ζ 0)
  rw [hInt]
  have hSym (a : PAMTorus L) : compactTorusHeat4 L δ (y - a) = compactTorusHeat4 L δ (a - y) := by
    simpa only [neg_sub] using compactTorusHeat4_neg L δ (a - y)
  simp_rw [hSym]
  rw [show (∫ a : PAMTorus L, (compactTorusHeat4 L δ (x - a) : ℂ) *
      (compactTorusHeat4 L δ (a - y) : ℂ)) = physicalUVDiagonal4 L δ (x - y) by
    simpa only [one_mul] using physicalUVBareHeatSandwich hδ (1 : ℂ) x y]
  have hOrd (e : Fin 1 × Bool) (he : e ≠ root) : uvArityEndpointAt root ord ζ e = ζ 0 := by
    simp only [uvArityEndpointAt, dif_neg he]
    rw [show ord.symm ⟨e, he⟩ = 0 from Subsingleton.elim _ _]
  have hRoot : uvArityEndpointAt root ord ζ root = 0 := by simp [uvArityEndpointAt]
  have hroot0 : root.1 = 0 := Subsingleton.elim _ _
  cases hr : root.2
  · have hR : root = (0, false) := Prod.ext hroot0 hr
    have hxy : x = 0 ∧ y = ζ 0 := ⟨by simpa only [x, hR] using hRoot,
      hOrd (0,true) (by simp [hR])⟩
    rw [hxy.1, hxy.2, zero_sub, physicalUVDiagonal4, compactTorusHeat4_neg]
    rfl
  · have hR : root = (0, true) := Prod.ext hroot0 hr
    have hxy : x = ζ 0 ∧ y = 0 := ⟨hOrd (0,false) (by simp [hR]), by simpa only [y, hR] using hRoot⟩
    rw [hxy.1, hxy.2, sub_zero]

theorem uvOrderedBareEntryCoeff4_split {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : Fin 1 × Bool) (ord : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ root})
    (g : ℂ) (Q : ℂ[X]) {M : ℕ} (hM : 2 ≤ M) (n : ℕ) (ζ : Fin 1 → PAMTorus L) :
    uvOrderedUVEntryCoeff4 u m δ φ root ord (monomial 1 g) Q M n ζ =
      uvOrderedBareEntryRemainderCoeff4 u m δ φ root ord g Q M n ζ -
        Q.coeff n * physicalUVDiagonal4 L δ (ζ 0) := by
  let D := uvRetainedConnectedCounts M 1
  let f (a : ℕ × ℕ) := ((monomial 1 g) ^ (2 * a.1) * (-Q) ^ a.2).coeff n *
    uvOrderedUVClass4 u m δ φ root ord a.1 a.2 ζ
  let f₀ (a : ℕ × ℕ) := if 0 < a.1 ∨ 2 ≤ a.2 then 0 else f a
  let f₁ (a : ℕ × ℕ) := if 0 < a.1 ∨ 2 ≤ a.2 then f a else 0
  have hD₁ : (0, 1) ∈ D := by
    change (0, 1) ∈ uvRetainedConnectedCounts M 1
    simp only [uvRetainedConnectedCounts, mem_filter, mem_product, mem_Ico, mem_range, Nat.sub_self]
    omega
  have hZero : uvOrderedUVClass4 u m δ φ root ord 0 0 ζ = 0 := by
    have hEmpty : uvOrderedConnectedDiagrams 0 0 root.1 = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i _
      have h := i.1.2
      rw [Fin.sum_univ_one] at h
      omega
    unfold uvOrderedUVClass4
    simp only [mul_zero, add_zero, hEmpty, sum_empty]
  have hGaussianSum : ∑ a ∈ D, f a = (∑ a ∈ D, f₁ a) + ∑ a ∈ D, f₀ a := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    change f a = f₁ a + f₀ a
    by_cases h : 0 < a.1 ∨ 2 ≤ a.2 <;> simp [h, f₁, f₀]
  have hBare : (∑ a ∈ D, f₀ a) = -(Q.coeff n * physicalUVDiagonal4 L δ (ζ 0)) := by
    rw [sum_eq_single_of_mem (0, 1) hD₁]
    · simp [f₀, f, uvOrderedBareEntryClass_diagonal hL hu huRe m hδ hφ hc]
    · rintro ⟨j, d⟩ _ hne
      by_cases h : 0 < j ∨ 2 ≤ d
      · simp [f₀, h]
      · have hj : j = 0 := by omega
        have hd : d = 0 := by
          subst j
          have hD1 : d ≠ 1 := fun hd => hne (Prod.ext rfl hd)
          omega
        simp [f₀, f, hj, hd, hZero]
  rw [uvOrderedUVEntryCoeff4, uvOrderedBareEntryRemainderCoeff4, uvBareEntryRemainderCounts, sum_filter]
  change (∑ a ∈ D, f a) = (∑ a ∈ D, f₁ a) - Q.coeff n * physicalUVDiagonal4 L δ (ζ 0)
  rw [hGaussianSum, hBare, sub_eq_add_neg]

theorem uvOrderedBareEntryCoeff4_integral_split {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (root : Fin 1 × Bool) (ord : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ root})
    (g : ℂ) (Q : ℂ[X]) {M : ℕ} (hM : 2 ≤ M) (n : ℕ)
    (hF : Integrable (uvOrderedBareEntryRemainderCoeff4 (L := L) u m δ φ root ord g Q M n)) :
    (∫ ζ : Fin 1 → PAMTorus L, uvOrderedUVEntryCoeff4 u m δ φ root ord (monomial 1 g) Q M n ζ) + Q.coeff n =
      ∫ ζ : Fin 1 → PAMTorus L, uvOrderedBareEntryRemainderCoeff4 u m δ φ root ord g Q M n ζ := by
  let diag (ζ : Fin 1 → PAMTorus L) := physicalUVDiagonal4 L δ (ζ 0)
  have hDiagI := physicalUVDiagonal4_integrable (L := L) hδ
  have hDiag : Integrable diag := ((volume_preserving_funUnique (Fin 1) (PAMTorus L)).integrable_comp
    hDiagI.aestronglyMeasurable).mpr hDiagI
  have hMass : (∫ ζ, diag ζ) = 1 :=
    ((volume_preserving_funUnique (Fin 1) (PAMTorus L)).integral_comp' (physicalUVDiagonal4 L δ)).trans
      (physicalUVDiagonal4_mass hδ)
  simp_rw [uvOrderedBareEntryCoeff4_split hL hu huRe m hδ hφ hc root ord g Q hM n]
  change (∫ ζ, uvOrderedBareEntryRemainderCoeff4 u m δ φ root ord g Q M n ζ - Q.coeff n * diag ζ) + Q.coeff n = _
  rw [integral_sub hF (hDiag.const_mul _), integral_const_mul, hMass, mul_one, sub_add_cancel]

/-- The actual ordered one-point entry mass cancels the bare
coefficient up to the summed Gaussian and multi-bare remainder. -/
theorem uvOrderedUVEntryCoeff4_bareMass_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ (M : ℕ), 2 ≤ M →
        ∀ (root : Fin 1 × Bool) (ord : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ root}) (g : ℂ) (Q : ℂ[X])
          {h q : ℝ}, ‖g‖ ^ 2 ≤ h → uvTruncatedCoefficientL1 M Q ≤ q →
          C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
          (∑ n ∈ range (M + 1), ‖(∫ ζ : Fin 1 → PAMTorus L,
            uvOrderedUVEntryCoeff4 u m δ φ root ord (monomial 1 g) Q M n ζ) + Q.coeff n‖) ≤
            4 * C ^ 4 * (h + q ^ 2) := by
  obtain ⟨C, hC, hBound⟩ := uvOrderedBareEntryRemainderCoeff4_weighted_bound P hκ hφ hc
  refine ⟨C, hC, ?_⟩
  intro L hL u m δ hL₁ hu hκu hm hδ hδ₁ M hM root ord g Q h q hg hQ hSmall hBare
  obtain ⟨hI, _, hMass⟩ := hBound hL₁ hu hκu hm hδ hδ₁ M root ord g Q hg hQ hSmall hBare
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) hMass
  rw [uvOrderedBareEntryCoeff4_integral_split hL₁ hu (hκ.trans_le hκu) m hδ hφ hc root ord g Q hM n
    (hI n).1]

end PAM4D
