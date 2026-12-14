import PAM4D.UVCommonDegree
import PAM4D.WilsonRetainedDegreeSplit

/-!
# Absolute retained degree allocations before grouping the ultraviolet diagrams
-/

open Finset Polynomial
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V : Type} [Fintype V]

theorem uvOrderedFamilyGaussianPositions_card4 (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v+1) → Bool) :
    (uvOrderedFamilyGaussianPositions ℓ w).card = ∑ v, (uvGaussianPositions (w v)).card := by
  have he : uvOrderedFamilyGaussianPositions ℓ w = (Finset.univ : Finset V).sigma
      (fun v => uvGaussianPositions (w v)) := by
    ext a
    simp only [uvOrderedFamilyGaussianPositions,uvGaussianPositions,Finset.mem_sigma,Finset.mem_filter,
      Finset.mem_univ,true_and]
  rw [he,Finset.card_sigma]

theorem uvOrderedFamilyGaussian_bare_card4 (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v+1) → Bool) :
    (∑ v, (uvGaussianPositions (w v)).card) + (∑ v, uvBareVertexCount (ℓ v) (w v)) =
      Fintype.card (UVChainInsertion ℓ) := by
  rw [← Finset.sum_add_distrib, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  simpa only [Fintype.card_fin] using uvGaussianPositions_card_add_bare (ℓ v) (w v)

private theorem uvArityWordCoefficient_abs_norm_sum4 (M : ℕ) (b d : ℕ) (g : ℂ) (Q : ℂ[X]) {h q : ℝ}
    (hg : ‖g‖^2 ≤ h) (hQ : uvTruncatedCoefficientL1 M Q ≤ q) :
    uvTruncatedCoefficientL1 M ((monomial 1 g)^b * (-Q)^d) ≤ (Real.sqrt h)^b * q^d := by
  have hh : 0 ≤ h := (sq_nonneg ‖g‖).trans hg
  have hq : 0 ≤ q := (uvTruncatedCoefficientL1_nonneg M Q).trans hQ
  have hSlope : ‖g‖ ≤ Real.sqrt h := (Real.le_sqrt (norm_nonneg _) hh).mpr hg
  have hb : uvTruncatedCoefficientL1 M ((monomial 1 g)^b) ≤ (Real.sqrt h)^b :=
    (uvTruncatedCoefficientL1_pow M b _).trans (pow_le_pow_left₀ (uvTruncatedCoefficientL1_nonneg M _)
      ((uvTruncatedCoefficientL1_monomial_one_le M g).trans hSlope) _)
  have hd : uvTruncatedCoefficientL1 M ((-Q)^d) ≤ q^d := by
    refine (uvTruncatedCoefficientL1_pow M d _).trans ?_
    rw [uvTruncatedCoefficientL1_neg]
    exact pow_le_pow_left₀ (uvTruncatedCoefficientL1_nonneg M _) hQ _
  exact (uvTruncatedCoefficientL1_mul M _ _).trans
    (mul_le_mul hb hd (uvTruncatedCoefficientL1_nonneg M _) (by positivity))

set_option maxHeartbeats 950000 in
/-- Sum absolute coefficients over all true retained slot degree lists
for an individual connected Wick word. This allows different
couplings and separate degree cutoffs in the original slot lists. -/
theorem uvArityAbsoluteSlotCoefficientSum_le (M : ℕ) (g : V → ℂ) (Q : V → ℂ[X])
    {h q : ℝ} (hg : ∀ i, ‖g i‖^2 ≤ h) (hQ : ∀ i, uvTruncatedCoefficientL1 M (Q i) ≤ q)
    (a : V → UVWordIndex M) [LinearOrder (UVChainInsertion (fun v => (a v).1))]
    (p : List (UVChainInsertion (fun v => (a v).1) × UVChainInsertion (fun v => (a v).1)))
    (hp : p ∈ diagramWickMatchingLists (uvOrderedFamilyGaussianPositions (fun v => (a v).1) (fun v => (a v).2))) :
    (∑ r ∈ wilsonRetainedSlotDegrees V M,
      ‖∏ v, uvArityWordCoefficient (monomial 1 (g v)) (Q v) (r v) (a v)‖) ≤
        h^p.length * q^(Fintype.card (UVChainInsertion (fun v => (a v).1)) - 2*p.length) := by
  let b (v : V) := (uvGaussianPositions (a v).2).card
  let d (v : V) := uvBareVertexCount (a v).1 (a v).2
  let ℓ (v : V) : ℕ := (a v).1
  let S (v : V) : ℂ[X] := (monomial 1 (g v))^(b v) * (-Q v)^(d v)
  have hGcount : ∑ v, b v = 2*p.length := by
    have hlen := diagramWickMatchingLists_length hp
    rw [uvOrderedFamilyGaussianPositions_card4] at hlen
    exact hlen.symm
  have hDcount : (∑ v, d v) = Fintype.card (UVChainInsertion ℓ)-2*p.length := by
    have he := uvOrderedFamilyGaussian_bare_card4 ℓ (fun v => (a v).2)
    change (∑ v, b v) + (∑ v, d v) = _ at he
    rw [hGcount] at he
    omega
  have hFull (v : V) :
      (∑ r : Fin (M+1), ‖(S v).coeff (r : ℕ)‖) ≤ (Real.sqrt h)^(b v) * q^(d v) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => ‖(S v).coeff r‖)]
    exact uvArityWordCoefficient_abs_norm_sum4 M _ _ _ _ (hg v) (hQ v)
  have hWord (v : V) (r : Fin (M+1)) :
      ‖uvArityWordCoefficient (monomial 1 (g v)) (Q v) r (a v)‖ ≤ ‖(S v).coeff (r : ℕ)‖ := by
    unfold uvArityWordCoefficient
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  calc
    _ ≤ ∑ r : V → Fin (M+1), ‖∏ v, uvArityWordCoefficient (monomial 1 (g v)) (Q v) (r v) (a v)‖ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _
    _ ≤ ∑ r : V → Fin (M+1), ∏ v, ‖(S v).coeff (r v : ℕ)‖ := by
      apply sum_le_sum
      intro r _
      rw [norm_prod]
      exact prod_le_prod (fun v _ => norm_nonneg _) (fun v _ => hWord v (r v))
    _ = ∏ v, ∑ r : Fin (M+1), ‖(S v).coeff (r : ℕ)‖ :=
      (Fintype.prod_sum (fun v (r : Fin (M+1)) => ‖(S v).coeff (r : ℕ)‖)).symm
    _ ≤ ∏ v, (Real.sqrt h)^(b v) * q^(d v) :=
      prod_le_prod (fun v _ => sum_nonneg (fun _ _ => norm_nonneg _)) (fun v _ => hFull v)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hGcount, hDcount, pow_mul]
      by_cases hV : Nonempty V
      · rcases hV with ⟨v⟩
        rw [Real.sq_sqrt ((sq_nonneg ‖g v‖).trans (hg v))]
      · letI : IsEmpty V := not_nonempty_iff.mp hV
        have hp₀ : p.length = 0 := by rw [Fintype.sum_empty] at hGcount; omega
        simp only [hp₀,mul_zero,pow_zero,Fintype.card_sigma,Fintype.sum_empty,Nat.sub_zero,mul_one]

/-- The physical slotwise coefficient is zero when the Gaussian and
bare insertion minima exceed the retained total degree. -/
theorem uvArityAbsoluteSlotCoefficient_zero_of_cutoff (M : ℕ) (G Q : V → ℂ[X])
    (a : V → UVWordIndex M) (r : V → Fin (M+1)) (hr : r ∈ wilsonRetainedSlotDegrees V M)
    (hCut : M < ∑ v, ((uvGaussianPositions (a v).2).card + 2*uvBareVertexCount (a v).1 (a v).2)) :
    (∏ v, uvArityWordCoefficient (G v) (Q v) (r v) (a v)) = 0 := by
  have hTotal : (∑ v, (r v : ℕ)) ≤ M := (mem_filter.mp hr).2
  have hEx : ∃ v, (r v : ℕ) < (uvGaussianPositions (a v).2).card + 2*uvBareVertexCount (a v).1 (a v).2 := by
    by_contra! h
    exact not_le_of_gt (hCut.trans_le (Finset.sum_le_sum (fun v _ => h v))) hTotal
  obtain ⟨v,hv⟩ := hEx
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  unfold uvArityWordCoefficient
  exact if_neg (not_le_of_gt hv)

/-- A word without a bare insertion contributes at exactly its number
of Gaussian insertions. This identifies the leading connected class
without canceling terms from different slot degrees. -/
theorem uvAritySlotCoefficient_zero_of_noBare_degree (M : ℕ) (g : V → ℂ) (Q : V → ℂ[X])
    (a : V → UVWordIndex M) (r : V → Fin (M+1))
    [LinearOrder (UVChainInsertion (fun v ↦ (a v).1))]
    (p : List (UVChainInsertion (fun v ↦ (a v).1) × UVChainInsertion (fun v ↦ (a v).1)))
    (hp : p ∈ diagramWickMatchingLists (uvOrderedFamilyGaussianPositions (fun v ↦ (a v).1) (fun v ↦ (a v).2)))
    (hBare : Fintype.card (UVChainInsertion (fun v ↦ (a v).1)) - 2*p.length = 0)
    (hDegree : (∑ v, (r v : ℕ)) ≠ 2*p.length) :
    (∏ v, uvArityWordCoefficient (monomial 1 (g v)) (Q v) (r v) (a v)) = 0 := by
  have hGcount := diagramWickMatchingLists_length hp
  rw [uvOrderedFamilyGaussianPositions_card4] at hGcount
  have he := uvOrderedFamilyGaussian_bare_card4 (fun v ↦ (a v).1) (fun v ↦ (a v).2)
  rw [← hGcount] at he
  have hBareSum : (∑ v, uvBareVertexCount (a v).1 (a v).2) = 0 := by omega
  have hBareSlot (v : V) : uvBareVertexCount (a v).1 (a v).2 = 0 := by
    have h := Finset.single_le_sum (f := fun j ↦ uvBareVertexCount (a j).1 (a j).2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    exact Nat.eq_zero_of_le_zero (h.trans_eq hBareSum)
  have hExists : ∃ v, (r v : ℕ) ≠ (uvGaussianPositions (a v).2).card := by
    by_contra! h
    apply hDegree
    simp only [h, ← hGcount]
  obtain ⟨v,hv⟩ := hExists
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  unfold uvArityWordCoefficient
  split_ifs
  · rw [hBareSlot v, pow_zero, mul_one, monomial_pow, one_mul]
    exact coeff_monomial_of_ne _ (Ne.symm hv)
  · rfl

end PAM4D
