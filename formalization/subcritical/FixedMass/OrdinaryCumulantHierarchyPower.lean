import FixedMass.PhysicalArityProfile

/-! The upward daughter and every binary product in the ordinary
hierarchy have total order one above their parent. -/

open Function MeasureTheory PAM4D
open scoped ENNReal Classical

noncomputable section
namespace FixedMass

theorem hierarchyRemaining_card {k : ℕ} (i : Fin k) :
    (hierarchyRemaining i).card = k-1 := by
  simp only [hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]

theorem hierarchyBinaryDaughterOrders {k : ℕ} (i : Fin k) (J : Finset (Fin k))
    (hJ : J ∈ (hierarchyRemaining i).powerset) :
    (J.card+1) + ((hierarchyRemaining i \ J).card+1) = k+1 := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
  rw [hierarchyRemaining_card] at h
  have hk : 0 < k := (Fin.pos i)
  omega

theorem ordinaryHierarchySource_le_of_arity_power (k : ℕ) (Q : ℕ → ℝ≥0∞) (C g : ℝ≥0∞)
    (hQ : ∀ j, 1 ≤ j → j ≤ k+1 → Q j ≤ C*g^j) :
    (∑ i : Fin k, (Q (k+1) + ∑ J ∈ (hierarchyRemaining i).powerset,
      Q (J.card+1)*Q ((hierarchyRemaining i \ J).card+1))) ≤
        (k : ℝ≥0∞) * ((C+(2^(k-1) : ℕ)*(C*C))*g^(k+1)) := by
  have hBinary (i : Fin k) (J : Finset (Fin k)) (hJ : J ∈ (hierarchyRemaining i).powerset) :
      Q (J.card+1)*Q ((hierarchyRemaining i \ J).card+1) ≤ (C*C)*g^(k+1) := by
    have hOrders := hierarchyBinaryDaughterOrders i J hJ
    exact (mul_le_mul' (hQ _ (by omega) (by omega)) (hQ _ (by omega) (by omega))).trans_eq (by
      rw [mul_mul_mul_comm,← pow_add,hOrders])
  have hAll (i : Fin k) :
      Q (k+1) + (∑ J ∈ (hierarchyRemaining i).powerset,
        Q (J.card+1)*Q ((hierarchyRemaining i \ J).card+1)) ≤
        (C+(2^(k-1) : ℕ)*(C*C))*g^(k+1) := by
    refine (add_le_add (hQ _ (by omega) le_rfl) (Finset.sum_le_sum (hBinary i))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,hierarchyRemaining_card,add_mul]
    simp only [mul_assoc]
  refine (Finset.sum_le_sum (fun i _ ↦ hAll i)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

theorem ordinaryHierarchySlotSource_sum_le_of_arity_power (k : ℕ)
    (Q : ℕ → ℝ≥0∞) (C g : ℝ≥0∞)
    (hQ : ∀ j, 1 ≤ j → j ≤ k+1 → Q j ≤ C*g^j) :
    (∑ i : Fin k, ordinaryHierarchySlotSource i Q) ≤
      (k : ℝ≥0∞) * ((C+(2^(k-1) : ℕ)*(C*C))*g^(k+1)) := by
  have h := ordinaryHierarchySource_le_of_arity_power k Q C g hQ
  have he (A B : Finset (Fin k)) :
      @SDiff.sdiff (Finset (Fin k)) (@Finset.instSDiff (Fin k) (Classical.decEq _)) A B =
        @SDiff.sdiff (Finset (Fin k)) (@Finset.instSDiff (Fin k) (instDecidableEqFin k)) A B := by
    rw [Subsingleton.elim (Classical.decEq (Fin k)) (instDecidableEqFin k)]
  simpa only [ordinaryHierarchySlotSource,Fintype.card_fin,he] using h

end FixedMass

