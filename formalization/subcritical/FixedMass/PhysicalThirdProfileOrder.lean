import FixedMass.PhysicalThirdDiagonalChannel
import FixedMass.PhysicalUpwardMassIdentity
import FixedMass.PhysicalArityProfile

/-! The two upward tests of the covariance equation use the same
three-slot relative profile as the actual third-order evolution. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) thirdUpwardFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

private theorem finTwo_add_one_mem_remaining (i : Fin 2) : i + 1 ∈ hierarchyRemaining i := by
  have h : i+1 ≠ i := by
    fin_cases i
    · exact fun he ↦ (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val he)
    · exact fun he ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  exact Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩

private def thirdUpwardSlotRelabel (i : Fin 2) :
    Option (Option {j : Fin 2 // j ∈ hierarchyRemaining i}) ≃ Fin 3 where
  toFun j := j.elim 0 (fun k ↦ k.elim 1 (fun _ ↦ 2))
  invFun j := Fin.cases none (fun k ↦ some (Fin.cases none (fun _ ↦
    some ⟨i+1,finTwo_add_one_mem_remaining i⟩) k)) j
  left_inv := by
    rintro (_ | (_ | j))
    · rfl
    · rfl
    · have hJ : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
      have h : j.1 = i+1 := by
        generalize hK : j.1 = k at hJ ⊢
        fin_cases i <;> fin_cases k <;> first | rfl | exact (hJ rfl).elim
      exact congrArg (fun k ↦ some (some k)) (Subtype.ext h.symm)
  right_inv := by intro j; fin_cases j <;> rfl

private theorem physicalThirdUpwardOrder_eq_canonical (i : Fin 2) :
    physicalThirdUpwardOrder i = ((thirdUpwardSlotRelabel i).prodCongr (Equiv.refl Bool)).trans
      taggedThirdCompleteEndpointOrder4.symm := by
  apply Equiv.ext
  rintro ⟨(_ | (_ | j)),b⟩
  · fin_cases i <;> cases b <;> rfl
  · fin_cases i <;> cases b <;> rfl
  · have hJ : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
    have h : j = ⟨i+1,finTwo_add_one_mem_remaining i⟩ := by
      apply Subtype.ext
      generalize hK : j.1 = k at hJ ⊢
      fin_cases i <;> fin_cases k <;> first | rfl | exact (hJ rfl).elim
    subst j
    fin_cases i <;> cases b <;> rfl

theorem physicalRelativeCumulant_thirdUpwardOrder_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (i : Fin 2) :
    physicalRelativeCumulant P ht (fun _ ↦ V) (physicalThirdUpwardOrder i) =
      physicalRelativeCumulant P ht (fun _ : Fin 3 ↦ V) taggedThirdCompleteEndpointOrder4.symm := by
  funext z
  rw [physicalThirdUpwardOrder_eq_canonical]
  unfold physicalRelativeCumulant
  simp only [Equiv.coe_trans,Function.comp_assoc]
  exact physicalHeatCumulant_slot_reindex P ht V (thirdUpwardSlotRelabel i)
    (Fin.cons 0 z ∘ taggedThirdCompleteEndpointOrder4.symm)

end FixedMass
