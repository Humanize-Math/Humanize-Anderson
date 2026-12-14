import PAM4D.UVGroupedEntryNorm

/-! Coefficientwise mass of the one-point UV entry after subtracting
the single deterministic insertion. -/

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical ENNReal Polynomial

noncomputable section

namespace PAM4D

def uvBareEntryRemainderCounts (M : ℕ) : Finset (ℕ × ℕ) :=
  (uvRetainedConnectedCounts M 1).filter (fun a => 0 < a.1 ∨ 2 ≤ a.2)

/-- The retained one-point remainder in the actual ordered exterior
coordinates, with the single bare insertion deleted. -/
def uvOrderedBareEntryRemainderCoeff4 {L : ℝ} [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) (root : Fin 1 × Bool) (ord : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ root})
    (g : ℂ) (Q : ℂ[X]) (M n : ℕ) (ζ : Fin 1 → PAMTorus L) : ℂ :=
  ∑ a ∈ uvBareEntryRemainderCounts M,
    ((monomial 1 g) ^ (2 * a.1) * (-Q) ^ a.2).coeff n *
      uvOrderedUVClass4 u m δ φ root ord a.1 a.2 ζ

private theorem uvBareEntryRemainder_majorant {C h q : ℝ} {M : ℕ}
    (hC : 1 ≤ C) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hSmall : C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2) (hBare : C * q ≤ 1 / 2) :
    (∑ a ∈ uvBareEntryRemainderCounts M, uvDiagramMajorant C h q 1 a.1 a.2) ≤ 4 * C ^ 4 * (h + q ^ 2) := by
  by_cases hM : 2 ≤ M
  · let G : Finset (ℕ × ℕ) := Ico 1 (M / 2 + 1) ×ˢ range (M / 2 + 1)
    let D : Finset (ℕ × ℕ) := ({0} : Finset ℕ) ×ˢ Ico 2 (M / 2 + 1)
    let F (a : ℕ × ℕ) := uvDiagramMajorant C h q 1 a.1 a.2
    have hF (a : ℕ × ℕ) : 0 ≤ F a := by
      unfold F uvDiagramMajorant
      exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (uvGaussianMajorant_nonneg C hh _))
        (pow_nonneg (mul_nonneg (zero_le_one.trans hC) hq) _)
    have hSub : uvBareEntryRemainderCounts M ⊆ G ∪ D := by
      intro a ha
      rcases mem_filter.mp ha with ⟨hRet, hRem⟩
      have hR := mem_product.mp (mem_filter.mp hRet).1
      have hJ := (mem_Ico.mp hR.1).2
      rcases hRem with hJpos | hD'
      · exact mem_union_left _ (mem_product.mpr ⟨mem_Ico.mpr ⟨hJpos, hJ⟩, hR.2⟩)
      · by_cases hJ0 : a.1 = 0
        · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr hJ0,
            mem_Ico.mpr ⟨hD', mem_range.mp hR.2⟩⟩)
        · exact mem_union_left _ (mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, hJ⟩, hR.2⟩)
    have hd : Disjoint G D := by
      refine disjoint_left.mpr fun a ha hb => ?_
      have hh := (mem_Ico.mp (mem_product.mp ha).1).1
      have h0 := mem_singleton.mp (mem_product.mp hb).1
      omega
    have hG : (∑ a ∈ G, F a) = ∑ j ∈ range (M / 2 - 1 + 1), ∑ d ∈ range (M / 2 + 1),
        uvDiagramMajorant C h q 1 (1 + j) d := by
      unfold G F
      rw [sum_product, sum_Ico_eq_sum_range]
      have hLen : M / 2 + 1 - 1 = M / 2 - 1 + 1 := by omega
      rw [hLen]
    have hD : (∑ a ∈ D, F a) ≤ ∑ d ∈ range (M / 2 + 1), uvDiagramMajorant C h q 1 0 (2 + d) := by
      unfold D F
      rw [sum_product, sum_singleton, sum_Ico_eq_sum_range]
      have hRange : range (M / 2 + 1 - 2) ⊆ range (M / 2 + 1) := range_mono (Nat.sub_le _ _)
      simpa only [Nat.add_comm] using sum_le_sum_of_subset_of_nonneg hRange
        (f := fun d => uvDiagramMajorant C h q 1 0 (2 + d)) (fun d _ _ => hF (0, 2 + d))
    calc
      _ ≤ ∑ a ∈ G ∪ D, F a := sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => hF a)
      _ = _ := sum_union hd
      _ ≤ _ := (add_le_add (le_of_eq hG) hD).trans
        (uvMean_entry_bound (M := M) (N := M / 2 - 1) (E := M / 2) (F := M / 2)
          (zero_le_one.trans hC) hh hq hSmall hBare (by omega))
  · have hEmpty : uvBareEntryRemainderCounts M = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨j,d⟩ h
      obtain ⟨hRet, hRem⟩ := mem_filter.mp h
      have hDeg := (mem_filter.mp hRet).2
      rcases hRem with hj | hd <;> omega
    rw [hEmpty, sum_empty]
    positivity

/-- Sum the actual anchored weighted mass of the entry remainders over
all retained degrees, with no factor proportional to the cutoff. -/
theorem uvOrderedBareEntryRemainderCoeff4_weighted_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ (M : ℕ) (root : Fin 1 × Bool) (ord : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ root}) (g : ℂ) (Q : ℂ[X])
        {h q : ℝ}, ‖g‖ ^ 2 ≤ h → uvTruncatedCoefficientL1 M Q ≤ q →
        C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
        let F := uvOrderedBareEntryRemainderCoeff4 (L := L) u m δ φ root ord g Q M
        let w := uvExteriorWeight P (n := 1) (L := L)
        (∀ n, Integrable (F n) ∧ Integrable (fun z => w z * ‖F n z‖)) ∧
        (∑ n ∈ range (M + 1), uvWeightedL1 volume w (F n)) ≤ 4 * C ^ 4 * (h + q ^ 2) ∧
        (∑ n ∈ range (M + 1), ‖∫ z, F n z‖) ≤ 4 * C ^ 4 * (h + q ^ 2) := by
  obtain ⟨B,hB,hClass⟩ := uvArityOrderedDiagramClass_integrable_weighted_le P hκ hφ hc
  let C := 4 * B ^ 2
  have hC : 1 ≤ C := by dsimp [C]; linarith [one_le_pow₀ (n := 2) hB]
  refine ⟨C,hC,?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ M root ord g Q h q hg hQ hSmall hBare
  let w := uvExteriorWeight P (n := 1) (L := L)
  let D := uvBareEntryRemainderCounts M
  let X (a : ℕ × ℕ) := uvOrderedUVClass4 (L := L) u m δ φ root ord a.1 a.2
  let c (n : ℕ) (a : ℕ × ℕ) := ((monomial 1 g) ^ (2 * a.1) * (-Q) ^ a.2).coeff n
  let F := uvOrderedBareEntryRemainderCoeff4 (L := L) u m δ φ root ord g Q M
  have hh : 0 ≤ h := (sq_nonneg ‖g‖).trans hg
  have hq : 0 ≤ q := (uvTruncatedCoefficientL1_nonneg M Q).trans hQ
  have hw₀ (ζ : Fin 1 → PAMTorus L) : 0 ≤ w ζ :=
    zero_le_one.trans (uvExteriorWeight_one_le P ζ)
  have hTerm (a : ℕ × ℕ) (ha : a ∈ D) :
      Integrable (X a) ∧ Integrable (fun ζ => w ζ * ‖X a ζ‖) ∧
      uvWeightedL1 volume w (X a) ≤ uvDiagramMajorant C 1 1 1 a.1 a.2 := by
    have hRem := (mem_filter.mp ha).2
    have hN : 0 < 2 * a.1 + a.2 := by rcases hRem with h | h <;> omega
    have h1 (i : UVOrderedDiagramIndex (2 * a.1 + a.2) 1 a.1)
        (hi : i ∈ uvOrderedConnectedDiagrams (2 * a.1 + a.2) a.1 root.1) :
        ‖(1 : ℂ)‖ ≤ (1 : ℝ) ^ a.1 * (1 : ℝ) ^ a.2 := by simp
    simpa only [X, uvOrderedUVClass4, one_mul] using
      hClass hL₁ hu hku hm hδ hδ₁ zero_le_one zero_le_one hN (by norm_num : 0 < (1 : ℕ)) root ord (fun _ => 1) h1
  have hAtDegree (n : ℕ) : Integrable (F n) ∧ Integrable (fun z => w z * ‖F n z‖) ∧
      uvWeightedL1 volume w (F n) ≤
        ∑ a ∈ D, ‖c n a‖ * uvDiagramMajorant C 1 1 1 a.1 a.2 := by
    have hSum := uvWeightedL1_sum_mul_le D w (uvExteriorWeight_continuous P L).measurable hw₀ (c n) X
      (fun a ha => (hTerm a ha).1) (fun a ha => (hTerm a ha).2.1)
    exact ⟨hSum.1, hSum.2.1, hSum.2.2.trans (sum_le_sum
      fun a ha => mul_le_mul_of_nonneg_left (hTerm a ha).2.2 (norm_nonneg _))⟩
  have hWeighted : (∑ n ∈ range (M + 1), uvWeightedL1 volume w (F n)) ≤ 4 * C ^ 4 * (h + q ^ 2) := by
    calc
      _ ≤ ∑ n ∈ range (M + 1), ∑ a ∈ D, ‖c n a‖ * uvDiagramMajorant C 1 1 1 a.1 a.2 :=
        sum_le_sum fun n _ => (hAtDegree n).2.2
      _ = ∑ a ∈ D, (∑ n ∈ range (M + 1), ‖c n a‖) * uvDiagramMajorant C 1 1 1 a.1 a.2 := by
        rw [sum_comm]
        simp_rw [sum_mul]
      _ ≤ ∑ a ∈ D, uvDiagramMajorant C h q 1 a.1 a.2 := by
        apply sum_le_sum
        intro a _
        have hUp := uvActualDiagram_scalar_norm_bound M a.1 a.2 g Q hg hQ
        have hMaj₀ : 0 ≤ uvDiagramMajorant C 1 1 1 a.1 a.2 := by
          unfold uvDiagramMajorant uvGaussianMajorant
          have hC₀ : 0 ≤ C := zero_le_one.trans hC
          positivity
        exact (mul_le_mul_of_nonneg_right hUp hMaj₀).trans_eq (by
          simp only [uvDiagramMajorant, uvGaussianMajorant, mul_one, mul_pow]
          ring)
      _ ≤ _ := uvBareEntryRemainder_majorant hC hh hq hSmall hBare
  refine ⟨fun n => ⟨(hAtDegree n).1, (hAtDegree n).2.1⟩, hWeighted, ?_⟩
  exact (sum_le_sum (fun n _ => uvMass_norm_le_weighted volume (uvExteriorWeight_one_le P)
    (hAtDegree n).1 (hAtDegree n).2.1)).trans hWeighted

end PAM4D
