import FixedMass.PhysicalMarkedPointFTC
import FixedMass.PhysicalHeatCumulant

/-! A fixed outer observation radius bounds the literal marked time
source on every joint gap event. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem exists_norm_physicalNormalizedMarkedPointFlow_le
    {Ω : Type*} [MeasurableSpace Ω] {m δ r₀ θ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ T, ∀ (ω : Ω),
      physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator ω) →
      ∀ x y, ‖physicalNormalizedMarkedPointFlow hm hr₀ hθ U (r₀*Real.exp T) x y ω s‖ ≤ B := by
  obtain ⟨C,hC,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le hθ
  let R := r₀*Real.exp T
  have hR : 0 < R := mul_pos hr₀ (Real.exp_pos _)
  let M := U.bound
  have hM : 0 ≤ M := U.bound_nonneg
  let q := R^2/δ
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let v := M+M^2*q
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  let j := (1+M*q)^2
  have hj : 0 ≤ j := sq_nonneg _
  let B := R^4*C*(2*(j*(2*R^2)*v))
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro s hs ω hGap x y
  let ρ := r₀*Real.exp s
  have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos _)
  have hρR : ρ ≤ R := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) hr₀.le
  let V := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
  let J := effectiveMarked (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
  have hF := effective_fields_norm_le hm (pow_pos hρ 2) (div_pos hδ (sq_pos_of_pos hρ))
    (U.operator ω) (U.operator_inner_symmetric ω) hGap
  change ‖V‖ ≤ ‖U.operator ω‖+‖U.operator ω‖^2*(δ/ρ^2)⁻¹ ∧
    ‖J‖ ≤ (1+‖U.operator ω‖*(δ/ρ^2)⁻¹)^2 at hF
  have hqρ : (δ/ρ^2)⁻¹ ≤ q := by
    rw [inv_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ.le hρR 2) hδ.le
  have hBv : ‖V‖ ≤ v := hF.1.trans (add_le_add (U.operator_norm_le ω)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) 2)
      hqρ (inv_nonneg.mpr (div_nonneg hδ.le (sq_nonneg _))) (sq_nonneg _)))
  have hBj : ‖J‖ ≤ j := hF.2.trans (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (mul_le_mul (U.operator_norm_le ω) hqρ
      (inv_nonneg.mpr (div_nonneg hδ.le (sq_nonneg _))) hM) _) 2)
  let H := cutoffHeatLog m hρ 0
  have hBH : ‖H‖ ≤ 2*R^2 := by
    have h := cutoffHeatLog_norm_le_of_le (s := 0) (t := 0) hm hρ le_rfl
    have hT : cutoffTime ρ 0 = ρ^2 := by simp [cutoffTime]
    rw [hT] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρR 2) (by norm_num))
  have hD₁ : ‖J*H*V‖ ≤ j*(2*R^2)*v := (norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hBj hBH (norm_nonneg _) hj)) hBv
      (norm_nonneg _) (by positivity))
  have hD₂ : ‖V*H*J‖ ≤ j*(2*R^2)*v := ((norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hBv hBH (norm_nonneg _) hv)) hBj
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hD : ‖J*H*V+V*H*J‖ ≤ 2*(j*(2*R^2)*v) :=
    (norm_add_le _ _).trans ((add_le_add hD₁ hD₂).trans_eq (by ring))
  rw [physicalNormalizedMarkedPointFlow_eq_at_logRadius]
  change ‖R^4*(physicalHeatSmoothedKernel hθ (J*H*V+V*H*J) (x,y)).re‖ ≤ B
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hR.le 4),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((hHeat _ _).trans (mul_le_mul_of_nonneg_left hD hC))) (pow_nonneg hR.le 4) |>.trans_eq (by dsimp only [B]; ring)

end FixedMass
