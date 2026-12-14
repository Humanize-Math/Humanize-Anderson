import FixedMass.PhysicalMeanUpwardIdentity
import FixedMass.PhysicalCovarianceAnchor
import FixedMass.PhysicalBinaryMassByArity

/-! The covariance entering the two-port mean contraction is the same
relative covariance as the one estimated on the screened path. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) meanUpwardFinDecEq : DecidableEq (Fin 1) := Classical.decEq _

private def meanUpwardSlotRelabel (i : Fin 1) :
    Option (Option {j : Fin 1 // j ∈ hierarchyRemaining i}) ≃ Fin 2 where
  toFun j := if j.isNone then 0 else 1
  invFun j := Fin.cases none (fun _ ↦ some none) j
  left_inv := by
    rintro (_ | (_ | j))
    · rfl
    · rfl
    · exact ((Finset.mem_erase.mp j.2).1 (Subsingleton.elim _ _)).elim
  right_inv := by intro j; fin_cases j <;> rfl

private theorem physicalMeanUpwardOrder_eq_canonical (i : Fin 1) :
    physicalMeanUpwardOrder i = ((meanUpwardSlotRelabel i).prodCongr (Equiv.refl Bool)).trans
      coarseCovarianceOrder := by
  apply Equiv.ext
  rintro ⟨(_ | (_ | j)),b⟩
  · fin_cases i <;> cases b <;> rfl
  · fin_cases i <;> cases b <;> rfl
  · exact ((Finset.mem_erase.mp j.2).1 (Subsingleton.elim _ _)).elim

theorem physicalRelativeCumulant_meanUpwardOrder_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (i : Fin 1) :
    physicalRelativeCumulant P ht (fun _ ↦ V) (physicalMeanUpwardOrder i) =
      physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder := by
  funext z
  rw [physicalMeanUpwardOrder_eq_canonical]
  unfold physicalRelativeCumulant
  simp only [Equiv.coe_trans,Function.comp_assoc]
  exact physicalHeatCumulant_slot_reindex P ht V (meanUpwardSlotRelabel i)
    (Fin.cons 0 z ∘ coarseCovarianceOrder)

theorem integral_physicalRelativeCovariance_eq_arityFullMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hB : ∀ ω, ‖V ω‖ ≤ M)
    (hS : ∀ a x, physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V) x) :
    (∫ z,physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder z) =
      physicalArityFullMass P ht V 2 := by
  let F := physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V)
  have hF : Continuous F := continuous_physicalHeatCumulant_of_operator_bound P ht hM _
    (fun _ ↦ hV) (fun _ ↦ hB)
  have hh := wilsonEndpointRelativeMass_eq_global coarseCovarianceOrder.symm F hF hS
  simpa only [one_pow,one_smul,F,wilsonEndpointRelativeProfile,Equiv.symm_symm,
    physicalRelativeCumulant,physicalArityFullMass] using hh

end FixedMass
