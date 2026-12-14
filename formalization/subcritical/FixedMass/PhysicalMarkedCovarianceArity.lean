import FixedMass.PhysicalMarkedArityProfile

/-! Identification of the normalized one-marked covariance with the
second marked arity profile. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMarkedArityProfile_eq_scaledCumulantNorm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t r M : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hM : 0 ≤ M) (V J : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    {k d : ℕ} (i : Fin k) (e : Fin k × Bool ≃ Fin (d+1))
    (hS : ∀ a x, physicalHeatCumulant P ht (physicalOneMarkedSlots V J i) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (physicalOneMarkedSlots V J i) x) :
    physicalMarkedArityProfile P ht V J r 8 k =
      ENNReal.ofReal (scaledCumulantNorm (2-2*(k:ℤ)) r
        (physicalRelativeCumulant P ht (physicalOneMarkedSlots V J i) e)) := by
  let A := physicalOneMarkedSlots V J i
  have hA (j : Fin k) (f : UnitTorusL2) : Measurable (fun ω => A j ω f) := by
    by_cases h : j=i
    · simpa only [A,physicalOneMarkedSlots,if_pos h] using hJ f
    · simpa only [A,physicalOneMarkedSlots,if_neg h] using hV f
  have hAb (j : Fin k) (ω : Ω) : ‖A j ω‖ ≤ M := by
    by_cases h : j=i
    · simpa only [A,physicalOneMarkedSlots,if_pos h] using hJb ω
    · simpa only [A,physicalOneMarkedSlots,if_neg h] using hVb ω
  let F := physicalHeatCumulant P ht A
  have hF : Continuous F := continuous_physicalHeatCumulant_of_operator_bound P ht hM A hA hAb
  have hR := endpointMarkedNorm_eq_scaledCumulantNorm hr k F e hF hS
  exact (physicalHeatCumulant_normalized_eq_markedArityProfile P ht V J i 8 k
    (Fintype.card_fin k) hV hJ hS).symm.trans hR

set_option maxHeartbeats 1300000 in
theorem physicalMarkedArityProfile_two_eq_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t r M : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hM : 0 ≤ M) (V J : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (hS : ∀ a x, physicalHeatCumulant P ht (![J,V] : Fin 2 → _) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (![J,V] : Fin 2 → _) x) :
    physicalMarkedArityProfile P ht V J r 8 2 =
      ENNReal.ofReal (scaledCumulantNorm (-2) r
        (physicalRelativeCumulant P ht (![J,V] : Fin 2 → _) coarseCovarianceOrder)) := by
  let A : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  have hA (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => A i ω f) := by
    fin_cases i
    · exact hJ f
    · exact hV f
  have hAb (i : Fin 2) (ω : Ω) : ‖A i ω‖ ≤ M := by
    fin_cases i
    · exact hJb ω
    · exact hVb ω
  let F := physicalHeatCumulant P ht A
  have hF : Continuous F := continuous_physicalHeatCumulant_of_operator_bound P ht hM A hA hAb
  have h := endpointMarkedNorm_eq_scaledCumulantNorm hr 2 F coarseCovarianceOrder hF hS
  have hEq : (fun i : Fin 2 => if i.val=0 then J else V) = A := by
    funext i
    fin_cases i <;> rfl
  simpa only [physicalMarkedArityProfile,hEq,F,A,physicalRelativeCumulant,
    show (2-2*(2:ℤ)) = -2 by norm_num] using h

end FixedMass
