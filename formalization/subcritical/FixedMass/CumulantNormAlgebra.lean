import FixedMass.CumulantWeightedTransport
import FixedMass.Model

/-! Weighted cumulant norms under addition and scalar multiplication. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem scaledCumulantNorm_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r) (p : ℤ)
    (F : (Fin n → UnitTorus) → ℂ) : 0 ≤ scaledCumulantNorm p r F :=
  mul_nonneg (zpow_nonneg hr.le _) (integral_nonneg fun z ↦
    mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)) (norm_nonneg _))

theorem scaledCumulantNorm_const_mul {n : ℕ} (p : ℤ) (r : ℝ) (c : ℂ)
    (F : (Fin n → UnitTorus) → ℂ) :
    scaledCumulantNorm p r (fun z ↦ c*F z) = ‖c‖*scaledCumulantNorm p r F := by
  unfold scaledCumulantNorm
  simp_rw [norm_mul,mul_left_comm (uvScaledExteriorWeight r 8 _),integral_const_mul]
  ring

theorem scaledCumulantNorm_add_le {n : ℕ} {r : ℝ} (hr : 0 < r) (p : ℤ)
    {F G : (Fin n → UnitTorus) → ℂ} (hF : Integrable F) (hG : Integrable G) :
    scaledCumulantNorm p r (fun z ↦ F z+G z) ≤ scaledCumulantNorm p r F+scaledCumulantNorm p r G := by
  let Z := Fin n → UnitTorus
  let w := uvScaledExteriorWeight (n := n) (L := 1) r 8
  have hw (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hc : Continuous w := uvScaledExteriorWeight_continuous r 8 1
  obtain ⟨A,hA⟩ := (isCompact_range hc).bddAbove
  have hI {H : Z → ℂ} (hH : Integrable H) : Integrable (fun z ↦ w z*‖H z‖) := by
    refine (hH.norm.const_mul A).mono' (hc.measurable.aestronglyMeasurable.mul hH.norm.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw z) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self z)) (norm_nonneg _)
  change r^p*(∫ z,w z*‖F z+G z‖) ≤ r^p*(∫ z,w z*‖F z‖)+r^p*(∫ z,w z*‖G z‖)
  rw [← mul_add,← integral_add (hI hF) (hI hG)]
  exact mul_le_mul_of_nonneg_left (integral_mono (hI (hF.add hG)) ((hI hF).add (hI hG))
    (fun z ↦ (mul_le_mul_of_nonneg_left (norm_add_le (F z) (G z)) (hw z)).trans_eq (mul_add _ _ _)))
      (zpow_nonneg hr.le _)

end FixedMass
