import FixedMass.PhysicalCoupledActivationTree

/-! The local history score has the squared geometric radius weight,
and discarding factors costs an exponentially small error per raw mark. -/

open PAM4D
open scoped FixedMass NNReal

namespace FixedMass
noncomputable section

namespace PhysicalCoupledLocationStage

theorem physicalActivationScoreConstant_eq_radius_ratio (q : ScreeningRadius)
    {δ r g : ℝ} (hδ : q.delta = δ) (hδ₀ : 0 < δ) (hr : 0 < r) :
    (physicalActivationScoreConstant q ⟨|g| * r⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩ : ℝ) =
      (|g|/δ)*(q.radius/r)^2 := by
  rw [physicalActivationScoreConstant,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_mk,
    hδ,Real.coe_toNNReal _ hδ₀.le]
  field_simp [hr.ne',hδ₀.ne']
  ring

theorem localStageScoreFactor_le_geometric (q : ScreeningRadius)
    {δ r g A L : ℝ} (hδ : q.delta = δ) (hδ₀ : 0 < δ) (hr : 0 < r) (hg : |g| ≤ 1) :
    localStageScoreFactor q ⟨|g| * r⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩ A L ≤
      (8*(A*L)^2/δ)*(q.radius/r)^2 := by
  rw [localStageScoreFactor,physicalActivationScoreConstant_eq_radius_ratio q hδ hδ₀ hr]
  have h := div_le_div_of_nonneg_right hg hδ₀.le
  calc
    _ ≤ (1/δ)*(q.radius/r)^2*(8*(A*L)^2) := by gcongr
    _ = _ := by ring

theorem physicalActivationScoreConstant_last_le (q : ScreeningRadius)
    {δ g : ℝ} (hδ : q.delta = δ) (hδ₀ : 0 < δ) (hg : |g| ≤ 1) :
    (physicalActivationScoreConstant q
      ⟨|g| * q.radius⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩ : ℝ)*(8+32*Real.exp 2) ≤
      (8+32*Real.exp 2)/δ := by
  rw [physicalActivationScoreConstant_eq_radius_ratio q hδ hδ₀ q.radius_pos,
    div_self q.radius_pos.ne',one_pow,mul_one]
  have h := div_le_div_of_nonneg_right hg hδ₀.le
  calc
    _ ≤ (1/δ)*(8+32*Real.exp 2) := by gcongr
    _ = _ := by ring

theorem physicalActivationScoreConstant_drop_error_le (q : ScreeningRadius)
    {δ r g A L : ℝ} (hδ : q.delta = δ) (hδ₀ : 0 < δ)
    (hr : 0 < r) (hqr : q.radius ≤ r) (hg : |g| ≤ 1) :
    (physicalActivationScoreConstant q ⟨|g| * r⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩ : ℝ)*
      (32*Real.exp 2*Real.exp (-(A*L))) ≤ (32*Real.exp 2/δ)*Real.exp (-(A*L)) := by
  rw [physicalActivationScoreConstant_eq_radius_ratio q hδ hδ₀ hr]
  have h₀ : |g|/δ ≤ 1/δ := div_le_div_of_nonneg_right hg hδ₀.le
  have hR : (q.radius/r)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg q.radius_pos.le hr.le) ((div_le_one hr).mpr hqr) 2
  have h₁ : (|g|/δ)*(q.radius/r)^2 ≤ 1/δ := by
    calc
      _ ≤ (|g|/δ)*1 := mul_le_mul_of_nonneg_left hR (div_nonneg (abs_nonneg _) hδ₀.le)
      _ ≤ _ := by simpa only [mul_one] using h₀
  calc
    _ ≤ (1/δ)*(32*Real.exp 2*Real.exp (-(A*L))) := by gcongr
    _ = _ := by ring

end PhysicalCoupledLocationStage
end
end FixedMass
