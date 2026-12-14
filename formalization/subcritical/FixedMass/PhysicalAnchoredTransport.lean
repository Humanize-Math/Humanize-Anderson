import FixedMass.PhysicalCumulantAnchoredNorm
import FixedMass.PhysicalCumulantTransport

/-! Radius transport in the complete anchored norm for physical
ordinary cumulants. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem integrable_weighted_physicalRelativeCumulant_of_operator_bound {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P] {t r M : ℝ} {n : ℕ}
    (ht : 0 < t) (hr : 0 < r) (hM : 0 ≤ M) (V : I → Ω → UnitTorusOperator)
    (hV : ∀ i f, Measurable (fun ω ↦ V i ω f)) (hBound : ∀ i ω, ‖V i ω‖ ≤ M)
    (e : I × Bool ≃ Fin (n+1)) :
    Integrable (fun z ↦ uvScaledExteriorWeight r 8 z * ‖physicalRelativeCumulant P ht V e z‖) := by
  obtain ⟨hF,B,hB⟩ := physicalRelativeCumulant_measurable_bounded P ht hM V e hV hBound
  let w := uvScaledExteriorWeight r 8 (L := 1) (n := n)
  have hw (z : Fin n → UnitTorus) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hW := uvScaledExteriorWeight_continuous (n := n) r 8 1
  obtain ⟨C,hC⟩ := (isCompact_range hW).bddAbove
  refine (integrable_const (C*B)).mono' (hW.measurable.mul hF.norm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hw z) (norm_nonneg _))]
  exact mul_le_mul (hC ⟨z,rfl⟩) (hB z) (norm_nonneg _) ((hw z).trans (hC ⟨z,rfl⟩))

set_option maxHeartbeats 850000 in
theorem exists_physicalOrdinaryCumulant_anchored_scaleTransport {α : ℝ}
    (hα : 0 < α) (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r R M : ℝ} (hr : 0 < r) (hRr : r < R), 0 ≤ M →
      ∀ (V : Fin k → Ω → UnitTorusOperator),
      (∀ i f, Measurable (fun ω ↦ V i ω f)) → (∀ i ω, ‖V i ω‖ ≤ M) →
      let ta := mul_pos hα (sq_pos_of_pos hr)
      let tb := mul_pos hα (sq_pos_of_pos (hr.trans hRr))
      (∀ a x, physicalHeatCumulant P ta V (fun j ↦ a+x j) = physicalHeatCumulant P ta V x) →
      (∀ a x, physicalHeatCumulant P tb V (fun j ↦ a+x j) = physicalHeatCumulant P tb V x) →
      aritySpatialScale R k * endpointAnchoredNorm R 8 (physicalHeatCumulant P tb V) ≤
        ENNReal.ofReal (C*(R/r)^(4-2*(k : ℤ))) *
          (aritySpatialScale r k * endpointAnchoredNorm r 8 (physicalHeatCumulant P ta V)) := by
  obtain ⟨C,hC,h⟩ := physicalRelativeCumulant_scaleTransport_uniform hα (2*k-1)
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r R M hr hRr hM V hV hBound ta tb hSta hStb
  have hR : 0 < R := hr.trans hRr
  have hI₀ := integrable_weighted_physicalRelativeCumulant_of_operator_bound P ta hr hM V hV hBound e
  have hI₁ := integrable_weighted_physicalRelativeCumulant_of_operator_bound P tb hR hM V hV hBound e
  rw [physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq P tb hR k V e hV hStb hI₁,
    physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq P ta hr k V e hV hSta hI₀,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h P hr hRr hM V hV hBound e (4-2*(k : ℤ)) hSta)

end FixedMass
