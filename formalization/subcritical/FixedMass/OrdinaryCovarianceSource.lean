import FixedMass.OrdinaryCumulantHierarchyPower

/-! The two-slot source contains only the third cumulant and the
products of one mean and one covariance. -/

open Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

theorem ordinaryCovarianceHierarchySource_eq (Q : ℕ → ℝ≥0∞) :
    (∑ i : Fin 2, ordinaryHierarchySlotSource i Q) = 2*Q 3 + 4*(Q 1*Q 2) := by
  have h₀ : hierarchyRemaining (0 : Fin 2) = {1} := by
    ext x
    fin_cases x <;> simp [hierarchyRemaining]
  have h₁ : hierarchyRemaining (1 : Fin 2) = {0} := by
    ext x
    fin_cases x <;> simp [hierarchyRemaining]
  have hP (x : Fin 2) : ({x} : Finset (Fin 2)).powerset = {∅,{x}} := by
    ext J
    simp only [Finset.mem_powerset,Finset.subset_singleton_iff,Finset.mem_insert,Finset.mem_singleton]
  have hN (x : Fin 2) : ∅ ∉ ({{x}} : Finset (Finset (Fin 2))) := by
    intro h
    have he := Finset.mem_singleton.mp h
    have hh := Finset.mem_singleton_self x
    rw [← he] at hh
    exact Finset.not_mem_empty x hh
  rw [Fin.sum_univ_two]
  unfold ordinaryHierarchySlotSource
  simp only [Fintype.card_fin,h₀,h₁,hP,Finset.sum_insert (hN _),
    Finset.sum_singleton,Finset.card_empty,Finset.card_singleton,Finset.sdiff_empty,Finset.sdiff_self]
  ring

theorem ordinaryCovarianceHierarchySource_le (Q : ℕ → ℝ≥0∞) {D₁ D₂ D₃ : ℝ≥0∞}
    (h₁ : Q 1 ≤ D₁) (h₂ : Q 2 ≤ D₂) (h₃ : Q 3 ≤ D₃) :
    (∑ i : Fin 2, ordinaryHierarchySlotSource i Q) ≤ 2*D₃ + 4*(D₁*D₂) := by
  rw [ordinaryCovarianceHierarchySource_eq]
  exact add_le_add (mul_le_mul_left' h₃ _) (mul_le_mul_left' (mul_le_mul' h₁ h₂) _)

end FixedMass

