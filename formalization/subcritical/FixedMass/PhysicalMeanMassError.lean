import FixedMass.PhysicalMeanUpwardMass
import FixedMass.PhysicalCovarianceProjection

/-! Quantitative separation of the scalar mean drift from its leading
heat coefficient at the physical covariance mass. -/

open MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_physicalMeanMass_drift_error {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r^2 ≤ 1 / 2 →
      ∀ (a : ℂ) (F : (Fin 3 → UnitTorus) → ℂ), Integrable F →
      let b := ∫ z,F z
      let drift := 2*a + physicalMeanUpwardMass m α r F + (2*Real.exp (-(m*r^2)) : ℝ)*a^2
      ‖drift-(2*a+(2*heatContractionConstant : ℝ)*b)‖ ≤
        C*ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*r^2) F) +
        (D*Real.exp (-(16*r^2)⁻¹)+2*heatContractionConstant*(m*r^2))*‖b‖ + 2*‖a‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_physicalMeanUpwardMass_defect_le hα hα'
  obtain ⟨D,hD,hHeat⟩ := exists_normalized_physicalHeat_at_origin_error
  refine ⟨C,D,hC,hD,?_⟩
  intro m r hm hr hr₁ a F hF b drift
  have hr₂ : r ≤ 1 := by nlinarith only [hr₁,sq_nonneg (r-1)]
  let e := Real.exp (-(m*r^2))
  let j := taggedHeatJ 1 (r^2)
  let c := 2*heatContractionConstant
  let k := D*Real.exp (-(16*r^2)⁻¹)+c*(m*r^2)
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm (sq_nonneg r)))
  have hCoeff : |e*j-c| ≤ k := by
    have hh := hHeat hm (sq_pos_of_pos hr) hr₁
    rw [normalized_physicalHeat_at_origin] at hh
    exact hh
  have hDecl :
      drift-(2*a+(c : ℂ)*b) =
        (physicalMeanUpwardMass m α r F-(e : ℂ)*(j : ℂ)*b) +
        ((e*j-c : ℝ) : ℂ)*b + (2*e : ℝ)*a^2 := by
    dsimp only [drift,e]
    push_cast
    ring
  have hSq : ‖(2*e : ℝ)*a^2‖ ≤ 2*‖a‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (by norm_num) he₀),norm_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) he₁) (sq_nonneg _)
  have hLinear : ‖((e*j-c : ℝ) : ℂ)*b‖ ≤ k*‖b‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)
  change ‖drift-(2*a+(c : ℂ)*b)‖ ≤ _
  rw [hDecl]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h hm hr hr₂ F hF) hLinear)) hSq)

end FixedMass
