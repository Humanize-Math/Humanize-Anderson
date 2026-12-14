import FixedMass.PhysicalGeneratorSymmetry
import FixedMass.PhysicalAnchoredTransport
import PAM4D.WilsonFiniteDuhamelSum

/-! Transport of the actual differentiated cumulant to the final
smoothing scale while its operators and probability law remain fixed. -/

open Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_generator_anchored_scaleTransport {α : ℝ} (hα : 0 < α)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r R M : ℝ} (hr : 0 < r) (hRr : r < R), 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator) (H : UnitTorusOperator),
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let ta := mul_pos hα (sq_pos_of_pos hr)
      let tb := mul_pos hα (sq_pos_of_pos (hr.trans hRr))
      let G (i : Fin k) := ordinaryGeneratorSlots V H i
      (∀ i a x, physicalHeatCumulant P ta (G i) ((a+·) ∘ x) = physicalHeatCumulant P ta (G i) x) →
      (∀ i a x, physicalHeatCumulant P tb (G i) ((a+·) ∘ x) = physicalHeatCumulant P tb (G i) x) →
      aritySpatialScale R k * endpointAnchoredNorm R 8 (fun x ↦ ∑ i, physicalHeatCumulant P tb (G i) x) ≤
        ENNReal.ofReal (C*(R/r)^(4-2*(k : ℤ))) *
          ∑ i, aritySpatialScale r k * endpointAnchoredNorm r 8 (physicalHeatCumulant P ta (G i)) := by
  obtain ⟨C,hC,h⟩ := exists_physicalOrdinaryCumulant_anchored_scaleTransport hα k e
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r R M hr hRr hM V H hV hB ta tb G hSta hStb
  let D := M+M*‖H‖*M
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hG (i j : Fin k) (ω : Ω) : ‖G i j ω‖ ≤ D := by
    by_cases hji : j = i
    · subst j
      simp only [G,ordinaryGeneratorSlots,Function.update_self]
      refine ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB ω) (norm_nonneg _)))
        (hB ω) (norm_nonneg _) (by positivity))).trans ?_
      exact le_add_of_nonneg_left hM
    · have hEq : G i j = V := by
        unfold G ordinaryGeneratorSlots
        letI : DecidableEq (Fin k) := Classical.decEq _
        exact Function.update_of_ne hji _ _
      rw [hEq]
      exact (hB ω).trans (le_add_of_nonneg_right (show 0 ≤ M*‖H‖*M by positivity))
  have hGm (i j : Fin k) (f : UnitTorusL2) : Measurable (fun ω ↦ G i j ω f) :=
    measurable_ordinaryGeneratorSlots_apply V hV H i j f
  have hF (i : Fin k) : Measurable (physicalHeatCumulant P tb (G i)) :=
    measurable_physicalHeatCumulant P tb (G i) (hGm i)
  apply (mul_le_mul_left' (endpointAnchoredNorm_finset_sum_le R 8 Finset.univ
    (fun i ↦ physicalHeatCumulant P tb (G i)) (fun i _ ↦ hF i)) (aritySpatialScale R k)).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ h P hr hRr hD (G i) (hGm i) (hG i) (hSta i) (hStb i)

end FixedMass

