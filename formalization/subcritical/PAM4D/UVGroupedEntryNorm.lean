import PAM4D.UVOrderedDiagramNorm

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical Polynomial

noncomputable section

namespace PAM4D

/-- Connected ultraviolet classes retained by the common total-degree cutoff. -/
def uvRetainedConnectedCounts (M k : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico (k - 1) (M / 2 + 1)) ×ˢ range (M / 2 + 1)).filter (fun a => 2 * a.1 + 2 * a.2 ≤ M)

/-- One connected Wick class, with exterior labels fixed across all diagram shapes. -/
def uvOrderedUVClass4 {L : ℝ} [Fact (0 < L)] (u m : ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ)
    {k : ℕ} (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
    (j d : ℕ) (ζ : Fin (k * 2 - 1) → PAMTorus L) : ℂ :=
  ∑ i ∈ uvOrderedConnectedDiagrams (2 * j + d) j root.1,
    uvArityOrderedPhysicalDiagram4 u m δ φ root ord i.1.1 i.2.2.1 ζ

/-- The retained UV coefficient in the common exterior labeling. -/
def uvOrderedUVEntryCoeff4 {L : ℝ} [Fact (0 < L)] (u m : ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ)
    {k : ℕ} (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
    (G Q : ℂ[X]) (M n : ℕ) (ζ : Fin (k * 2 - 1) → PAMTorus L) : ℂ :=
  ∑ a ∈ uvRetainedConnectedCounts M k,
    (G ^ (2 * a.1) * (-Q) ^ a.2).coeff n * uvOrderedUVClass4 u m δ φ root ord a.1 a.2 ζ

private theorem uvDiagramMajorant_unit_mul (C h q : ℝ) (k j d : ℕ) :
    uvDiagramMajorant C 1 1 k j d * (h ^ j * q ^ d) = uvDiagramMajorant C h q k j d := by
  simp only [uvDiagramMajorant, uvGaussianMajorant, mul_one, mul_pow]
  ring

theorem uvRetainedConnectedCounts_majorant {C h q : ℝ} {M k : ℕ}
    (hC : 1 ≤ C) (hh : 0 ≤ h) (hq : 0 ≤ q) (hk : 2 ≤ k)
    (hSmall : C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2) (hBare : C * q ≤ 1 / 2) :
    (∑ a ∈ uvRetainedConnectedCounts M k, uvDiagramMajorant C h q k a.1 a.2) ≤
      (8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1) := by
  by_cases hCut : 2 * (k - 1) ≤ M
  · have hNonnegative (a : ℕ × ℕ) : 0 ≤ uvDiagramMajorant C h q k a.1 a.2 := by
      unfold uvDiagramMajorant
      exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (uvGaussianMajorant_nonneg C hh _))
        (pow_nonneg (mul_nonneg (zero_le_one.trans hC) hq) _)
    let R : Finset (ℕ × ℕ) := (Ico (k - 1) (M / 2 + 1)) ×ˢ range (M / 2 + 1)
    have hSub : uvRetainedConnectedCounts M k ⊆ R := filter_subset _ _
    have hRect : (∑ a ∈ uvRetainedConnectedCounts M k, uvDiagramMajorant C h q k a.1 a.2) ≤
        ∑ a ∈ R, uvDiagramMajorant C h q k a.1 a.2 :=
      sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => hNonnegative a)
    refine hRect.trans ?_
    unfold R
    rw [Finset.sum_product, Finset.sum_Ico_eq_sum_range]
    have hLen : M / 2 + 1 - (k - 1) = M / 2 - (k - 1) + 1 := by omega
    rw [hLen]
    simpa only [Nat.add_comm] using uvHigher_entry_bound (M := M) (N := M / 2 - (k - 1)) (E := M / 2)
      hC hh hq hk hSmall hBare (by omega)
  · have hEmpty : uvRetainedConnectedCounts M k = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨j,d⟩ h
      obtain ⟨hPos,hDegree⟩ := mem_filter.mp h
      have hLower := (mem_Ico.mp (mem_product.mp hPos).1).1
      omega
    rw [hEmpty, sum_empty]
    positivity

set_option maxHeartbeats 500000 in
/-- The summed weighted coefficient norm for the physically anchored UV
    entry. The scalar ℓ¹ sum is taken before the Wick-class majorant. -/
theorem uvOrderedUVEntryCoeff4_weighted_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {M k : ℕ}, 2 ≤ k → ∀ (root : Fin k × Bool)
        (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root}) (g : ℂ) (Q : ℂ[X]) {h q : ℝ},
        ‖g‖ ^ 2 ≤ h → uvTruncatedCoefficientL1 M Q ≤ q →
        C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
        (∑ n ∈ range (M + 1), uvWeightedL1 volume (uvExteriorWeight P)
          (uvOrderedUVEntryCoeff4 (L := L) u m δ φ root ord (monomial 1 g) Q M n)) ≤
            (8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1) := by
  obtain ⟨B,hB,hClass⟩ := uvArityOrderedDiagramClass_integrable_weighted_le P hκ hφ hc
  let C := 4 * B ^ 2
  have hC : 1 ≤ C := by
    have hb2 := one_le_pow₀ (n := 2) hB
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ M k hk root ord g Q h q hg hQ hSmall hBare
  let w := uvExteriorWeight P (n := k * 2 - 1) (L := L)
  let U := uvRetainedConnectedCounts M k
  let T (a : ℕ × ℕ) : (Fin (k * 2 - 1) → PAMTorus L) → ℂ :=
    uvOrderedUVClass4 u m δ φ root ord a.1 a.2
  let c (n : ℕ) (a : ℕ × ℕ) := ((monomial 1 g) ^ (2 * a.1) * (-Q) ^ a.2).coeff n
  have hh : 0 ≤ h := (sq_nonneg ‖g‖).trans hg
  have hq : 0 ≤ q := (uvTruncatedCoefficientL1_nonneg M Q).trans hQ
  have hw₀ (ζ : Fin (k * 2 - 1) → PAMTorus L) : 0 ≤ w ζ :=
    zero_le_one.trans (uvExteriorWeight_one_le P ζ)
  have hTerm (a : ℕ × ℕ) (ha : a ∈ U) :
      Integrable (T a) ∧ Integrable (fun ζ => w ζ * ‖T a ζ‖) ∧
      uvWeightedL1 volume w (T a) ≤ uvDiagramMajorant C 1 1 k a.1 a.2 := by
    have ha₁ : k - 1 ≤ a.1 := (mem_Ico.mp (mem_product.mp (mem_filter.mp ha).1).1).1
    have hN : 0 < 2 * a.1 + a.2 := by omega
    have h1 (i : UVOrderedDiagramIndex (2 * a.1 + a.2) k a.1)
        (hi : i ∈ uvOrderedConnectedDiagrams (2 * a.1 + a.2) a.1 root.1) :
        ‖(1 : ℂ)‖ ≤ (1 : ℝ) ^ a.1 * (1 : ℝ) ^ a.2 := by simp
    simpa only [T, uvOrderedUVClass4, one_mul] using
      hClass hL₁ hu hku hm hδ hδ₁ zero_le_one zero_le_one hN (by omega : 0 < k) root ord (fun _ => 1) h1
  have hAtDegree (n : ℕ) : uvWeightedL1 volume w
      (uvOrderedUVEntryCoeff4 (L := L) u m δ φ root ord (monomial 1 g) Q M n) ≤
        ∑ a ∈ U, ‖c n a‖ * uvDiagramMajorant C 1 1 k a.1 a.2 := by
    have hSum := uvWeightedL1_sum_mul_le U w (uvExteriorWeight_continuous P L).measurable hw₀ (c n) T
      (fun a ha => (hTerm a ha).1) (fun a ha => (hTerm a ha).2.1)
    exact hSum.2.2.trans (sum_le_sum
      fun a ha => mul_le_mul_of_nonneg_left (hTerm a ha).2.2 (norm_nonneg _))
  calc
    _ ≤ ∑ n ∈ range (M + 1), ∑ a ∈ U, ‖c n a‖ * uvDiagramMajorant C 1 1 k a.1 a.2 :=
      sum_le_sum fun n _ => hAtDegree n
    _ = ∑ a ∈ U, (∑ n ∈ range (M + 1), ‖c n a‖) * uvDiagramMajorant C 1 1 k a.1 a.2 := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ ≤ ∑ a ∈ U, uvDiagramMajorant C h q k a.1 a.2 := by
      apply sum_le_sum
      intro a ha
      have hUp := uvActualDiagram_scalar_norm_bound M a.1 a.2 g Q hg hQ
      have hMaj₀ : 0 ≤ uvDiagramMajorant C 1 1 k a.1 a.2 := by
        unfold uvDiagramMajorant uvGaussianMajorant
        have hC₀ := zero_le_one.trans hC
        positivity
      exact (mul_le_mul_of_nonneg_right hUp hMaj₀).trans_eq
        ((mul_comm _ _).trans (uvDiagramMajorant_unit_mul C h q k a.1 a.2))
    _ ≤ _ := uvRetainedConnectedCounts_majorant hC hh hq hk hSmall hBare

end PAM4D
