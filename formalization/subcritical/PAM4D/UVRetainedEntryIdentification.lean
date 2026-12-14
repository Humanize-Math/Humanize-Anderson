import PAM4D.UVGroupedCoefficient
import PAM4D.UVGroupedEntryNorm

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical Polynomial ContinuousMap

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {k : ℕ}

/-- Convert the grouped cutoff sum to the same fixed-count entry profile
    whose weighted norm is bounded in `UVGroupedEntryNorm`. -/
theorem uvOrderedGroupedCoeff_eq_retainedUVEntryCoeff4 (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) (root : Fin k × Bool)
    (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
    (G Q : ℂ[X]) (M n : ℕ) (ζ : Fin (k * 2 - 1) → PAMTorus L) :
    (∑ b : UVOrderedGroupedCutoffDiagram M k,
      if ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst b.1.2.2.2.2.1) root.1 v then
        (G ^ (2 * b.1.1.val) * (-Q) ^ b.1.2.1.val).coeff n *
          uvArityOrderedPhysicalDiagram4 u m δ φ root ord b.1.2.2.1.1 b.1.2.2.2.2.1 ζ
      else 0) = uvOrderedUVEntryCoeff4 u m δ φ root ord G Q M n ζ := by
  let F (a : ℕ × ℕ) :=
    (G ^ (2 * a.1) * (-Q) ^ a.2).coeff n * uvOrderedUVClass4 u m δ φ root ord a.1 a.2 ζ
  let B := range (M + 1) ×ˢ range (M + 1)
  let U := uvRetainedConnectedCounts M k
  have hRows : (∑ j : Fin (M + 1), ∑ d : Fin (M + 1),
      if 2 * j.val + 2 * d.val ≤ M then F (j.val,d.val) else 0) =
        ∑ a ∈ B, if 2 * a.1 + 2 * a.2 ≤ M then F a else 0 := by
    rw [Finset.sum_product]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ d : Fin (M + 1),
      if 2 * j + 2 * d.val ≤ M then F (j,d.val) else 0) (M + 1)]
    apply sum_congr rfl
    intro j hj
    exact Fin.sum_univ_eq_sum_range (fun d => if 2 * j + 2 * d ≤ M then F (j,d) else 0) (M + 1)
  have hSub : U ⊆ B := by
    rintro ⟨j,d⟩ h
    obtain ⟨hPos,hDegree⟩ := mem_filter.mp h
    have hj := (mem_Ico.mp (mem_product.mp hPos).1).2
    have hd := mem_range.mp (mem_product.mp hPos).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hOutside (a : ℕ × ℕ) (ha : a ∈ B) (hna : a ∉ U) :
      (if 2 * a.1 + 2 * a.2 ≤ M then F a else 0) = 0 := by
    rcases a with ⟨j,d⟩
    by_cases hDegree : 2 * j + 2 * d ≤ M
    · have hMin : j < k - 1 := by
        apply Nat.lt_of_not_ge
        intro hj
        exact hna (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_Ico.mpr ⟨hj,by omega⟩, mem_range.mpr (by omega)⟩,hDegree⟩)
      have hEmpty : uvOrderedConnectedDiagrams (2 * j + d) j root.1 = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro i hi
        exact (not_le_of_gt hMin) (uvOrderedConnectedDiagrams_min_pairings hi)
      simp only [F, hDegree, if_true, uvOrderedUVClass4, hEmpty, sum_empty, mul_zero]
    · simp only [hDegree, if_false]
  calc
    _ = ∑ j : Fin (M + 1), ∑ d : Fin (M + 1),
        if 2 * j.val + 2 * d.val ≤ M then F (j.val,d.val) else 0 := by
      have hGrouped := uvOrderedGroupedSum_eq_rows M k root.1
        (fun j d i => (G ^ (2 * j) * (-Q) ^ d).coeff n *
          uvArityOrderedPhysicalDiagram4 u m δ φ root ord i.1.1 i.2.2.1 ζ)
      simp_rw [← Finset.mul_sum] at hGrouped
      exact hGrouped
    _ = ∑ a ∈ B, if 2 * a.1 + 2 * a.2 ≤ M then F a else 0 := hRows
    _ = ∑ a ∈ U, if 2 * a.1 + 2 * a.2 ≤ M then F a else 0 :=
      (sum_subset hSub hOutside).symm
    _ = _ := sum_congr rfl fun a ha => if_pos (mem_filter.mp ha).2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

set_option maxHeartbeats 500000 in
/-- The actual smooth white-noise Bochner cumulants obey the summed
    weighted UV bound, for one continuous sample version at all retained
    degrees and exterior coordinates. -/
theorem uvArityRetainedWhiteEntry4_weighted_bound [IsProbabilityMeasure P]
    (p : ℕ) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {k : ℕ}
      (_hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      {u m : ℂ} {δ : ℝ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re) (_hm : 0 ≤ (m * u).re)
      (hδ : 0 < δ), δ ≤ 1 → ∀ {M : ℕ}, 2 ≤ k →
      ∀ (root : Fin k × Bool) (ord : Fin (k * 2 - 1) ≃ {e : Fin k × Bool // e ≠ root})
        (g : ℂ) {Q : ℂ[X]}, VanishesBelow 2 Q →
        ∀ {h q : ℝ}, ‖g‖ ^ 2 ≤ h → uvTruncatedCoefficientL1 M Q ≤ q →
        C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
        ∃ (B : ℝ) (hφM : Measurable (torusRealMollifier L φ))
          (hSup : ∀ a, |torusRealMollifier L φ a| ≤ B) (A : Ω → C(PAMTorus L, ℂ)),
          Measurable (Function.uncurry fun a ω => A ω a) ∧
          (∀ a, (fun ω => A ω a) =ᵐ[P] fun ω => (W.evaluate (mollifierNoiseTest hφM hSup a) ω : ℂ)) ∧
          (∀ n ≤ M, uvArityRetainedWhiteEntry4 (P := P) hu (hκ.trans_le hku) m hδ root ord (monomial 1 g) Q M n A =
            uvOrderedUVEntryCoeff4 u m δ φ root ord (monomial 1 g) Q M n) ∧
          (∑ n ∈ range (M + 1), uvWeightedL1 volume (uvExteriorWeight p)
            (uvArityRetainedWhiteEntry4 (P := P) hu (hκ.trans_le hku) m hδ root ord (monomial 1 g) Q M n A)) ≤
              (8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1) := by
  obtain ⟨C,hC,hNorm⟩ := uvOrderedUVEntryCoeff4_weighted_bound p hκ hφ.continuous hc
  refine ⟨C,hC,?_⟩
  intro L hL₀ k hL W u m δ hu hku hm hδ hδ₁ M hk root ord g Q hQ h q hg hq hSmall hBare
  have hG : VanishesBelow 1 (monomial 1 g) := by
    intro r hr
    exact coeff_monomial_of_ne _ (Nat.ne_of_gt hr)
  obtain ⟨B,hφM,hSup,A,hMeas,hVersion,hGrouped⟩ :=
    uvAritySmoothedCoefficient_totalDegree_grouped_of_whiteNoise hL W hφ hc hu (hκ.trans_le hku) m hδ
      root ord hG hQ M
  have hExact (n : ℕ) (hn : n ≤ M) :
      uvArityRetainedWhiteEntry4 (P := P) hu (hκ.trans_le hku) m hδ root ord (monomial 1 g) Q M n A =
        uvOrderedUVEntryCoeff4 u m δ φ root ord (monomial 1 g) Q M n := by
    funext ζ
    exact (hGrouped n hn ζ).trans (uvOrderedGroupedCoeff_eq_retainedUVEntryCoeff4
      u m δ φ root ord (monomial 1 g) Q M n ζ)
  refine ⟨B,hφM,hSup,A,hMeas,hVersion,hExact,?_⟩
  calc
    _ = ∑ n ∈ range (M + 1), uvWeightedL1 volume (uvExteriorWeight p)
        (uvOrderedUVEntryCoeff4 u m δ φ root ord (monomial 1 g) Q M n) := by
      exact sum_congr rfl fun n hn => congrArg (uvWeightedL1 volume (uvExteriorWeight p))
        (hExact n (Nat.le_of_lt_succ (mem_range.mp hn)))
    _ ≤ _ := hNorm hL hu hku hm hδ hδ₁ hk root ord g Q hg hq hSmall hBare

end PAM4D
