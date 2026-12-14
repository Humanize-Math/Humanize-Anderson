import FixedMass.PhysicalHeatConnector
import FixedMass.CumulantWeightedTransport

/-! A constant-mode contraction against the actual residual heat
connector is controlled by the weighted cumulant norm. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 650000 in
theorem exists_physicalConnectorMass_bound {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      ∀ {n : ℕ} (i j : Fin n) (F : (Fin n → UnitTorus) → ℂ), Integrable F →
      ‖∫ z, physicalResidualConnector m α (r^2) (z i-z j) * F z‖ ≤ C * scaledCumulantNorm (-2) r F := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_bound hα hα' 8
  refine ⟨C,hC,?_⟩
  intro m r hm hr hR n i j F hF
  let K (z : Fin n → UnitTorus) := physicalResidualConnector m α (r^2) (z i-z j)
  let w := uvScaledExteriorWeight (n := n) (L := 1) r 8
  let D := C*r⁻¹^2
  have hD : 0 ≤ D := mul_nonneg hC (sq_nonneg _)
  have hK : Measurable K := (measurable_physicalResidualConnector _ _ _).comp
    ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hKb (z : Fin n → UnitTorus) : ‖K z‖ ≤ D := by
    have hh := (h hm hr hR).1 (z i-z j)
    exact ENNReal.ofReal_le_ofReal_iff hD |>.mp (by rwa [ofReal_norm_eq_enorm])
  have hw : Continuous w := uvScaledExteriorWeight_continuous r 8 1
  obtain ⟨A,hA⟩ := (isCompact_range hw).bddAbove
  have hw1 (z : Fin n → UnitTorus) : 1 ≤ w z := uvScaledExteriorWeight_one_le hr 8 z
  have hW : Integrable (fun z ↦ w z * ‖F z‖) := by
    refine (hF.norm.const_mul A).mono' (hw.measurable.aestronglyMeasurable.mul hF.norm.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (hw1 z)) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self z)) (norm_nonneg _)
  have hProduct : Integrable (fun z ↦ K z * F z) := by
    refine (hF.norm.const_mul D).mono' (hK.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hKb z) (norm_nonneg _)
  calc
    _ ≤ ∫ z, ‖K z * F z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, D * (w z * ‖F z‖) :=
      integral_mono hProduct.norm (hW.const_mul D) fun z ↦ by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hKb z) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (hw1 z)) hD)
    _ = _ := by
      rw [integral_const_mul,scaledCumulantNorm]
      change _ = C*(r^(-2:ℤ)*_)
      dsimp only [D,w]
      rw [zpow_neg,zpow_ofNat,inv_pow]
      ring

end FixedMass

