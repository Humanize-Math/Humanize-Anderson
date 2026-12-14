import FixedMass.ScreenedInverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Physical logarithmic time and the bounded formulas for the
effective fields between modifications, v9, §3.1. -/

open PAM4D

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def cutoffTime (r₀ s : ℝ) : ℝ := r₀ ^ 2 * Real.exp (2 * s)

theorem cutoffTime_pos {r₀ : ℝ} (h : 0 < r₀) (s : ℝ) : 0 < cutoffTime r₀ s := by
  unfold cutoffTime
  positivity

theorem hasDerivAt_cutoffTime (r₀ s : ℝ) :
    HasDerivAt (cutoffTime r₀) (2 * cutoffTime r₀ s) s := by
  convert (((hasDerivAt_id s).const_mul 2).exp).const_mul (r₀ ^ 2) using 1
  simp [cutoffTime, id]
  ring

def cutoffGreenLog (m : ℝ) (hm : 0 < m) (r₀ s : ℝ) : UnitTorusOperator :=
  cutoffGreenPath m hm (cutoffTime r₀ s)

def cutoffHeatLog (m : ℝ) {r₀ : ℝ} (hr : 0 < r₀) (s : ℝ) : UnitTorusOperator :=
  (2 * cutoffTime r₀ s) • massiveHeat m (cutoffTime r₀ s) (cutoffTime_pos hr s)

theorem cutoffHeatLog_norm_le_of_le {m r₀ s t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hst : s ≤ t) :
    ‖cutoffHeatLog m hr s‖ ≤ 2 * cutoffTime r₀ t := by
  have hτ := cutoffTime_pos hr s
  have hTime : cutoffTime r₀ s ≤ cutoffTime r₀ t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (by norm_num))) (sq_nonneg _)
  have hHeat := (massiveHeat_norm_le hτ).trans (freeHeatSymbol_le_one hτ.le hm.le)
  have hτ' : 0 ≤ 2 * cutoffTime r₀ s := by positivity
  calc
    _ ≤ ‖2 * cutoffTime r₀ s‖ * ‖massiveHeat m (cutoffTime r₀ s) hτ‖ := norm_smul_le _ _
    _ = (2 * cutoffTime r₀ s) * ‖massiveHeat m (cutoffTime r₀ s) hτ‖ := by rw [Real.norm_of_nonneg hτ']
    _ ≤ (2 * cutoffTime r₀ s) * 1 := mul_le_mul_of_nonneg_left hHeat hτ'
    _ = _ := mul_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left hTime (by norm_num)

theorem hasDerivAt_cutoffGreenLog {m r₀ : ℝ} (hm : 0 < m) (hr : 0 < r₀) (s : ℝ) :
    HasDerivAt (cutoffGreenLog m hm r₀) (cutoffHeatLog m hr s) s := by
  exact (hasDerivAt_cutoffGreenPath hm (cutoffTime_pos hr s)).scomp s (hasDerivAt_cutoffTime r₀ s)

theorem effective_potential_log_derivative {m r₀ s : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreenLog m hm r₀ s)) :
    let K := cutoffGreenLog m hm r₀ s
    HasDerivAt (fun t ↦ effectivePotential (cutoffGreenLog m hm r₀ t) U)
      (effectivePotential K U * cutoffHeatLog m hr s * effectivePotential K U) s :=
  effective_potential_derivative (hasDerivAt_cutoffGreenLog hm hr s) hInv

theorem effective_marked_log_derivative {m r₀ s : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreenLog m hm r₀ s)) :
    let K := cutoffGreenLog m hm r₀ s
    HasDerivAt (fun t ↦ effectiveMarked (cutoffGreenLog m hm r₀ t) U)
      (effectiveMarked K U * cutoffHeatLog m hr s * effectivePotential K U +
        effectivePotential K U * cutoffHeatLog m hr s * effectiveMarked K U) s :=
  effective_marked_derivative (hasDerivAt_cutoffGreenLog hm hr s) hInv

theorem effective_fields_eq_of_screenedInverse {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) :
    let K := cutoffGreen m τ hm hτ
    let R := screenedInverse m τ hm hτ U
    effectivePotential K U = U + U * R * U ∧
      effectiveMarked K U = (1 + U * R) * (1 + R * U) := by
  let K := cutoffGreen m τ hm hτ
  let B := Ring.inverse (1 - U * K)
  let R := screenedInverse m τ hm hτ U
  have hl : (1 - U * K) * B = 1 := Ring.mul_inverse_cancel _ hInv
  have hr : B * (1 - U * K) = 1 := Ring.inverse_mul_cancel _ hInv
  have hV : effectivePotential K U = U + U * R * U := by
    simpa only [effectivePotential, screenedInverse, mul_assoc] using
      (screened_resolvent_algebra hl hr).2.2.2
  have hVK : effectivePotential K U * K = U * R := by
    change (B * U) * K = U * (K * B)
    have h₁ : B - U * K * B = 1 := by simpa only [sub_mul, one_mul] using hl
    have h₂ : B - B * (U * K) = 1 := by simpa only [mul_sub, mul_one] using hr
    simpa only [sub_sub_cancel, mul_assoc] using congrArg (B - ·) (h₂.trans h₁.symm)
  have hKV : K * effectivePotential K U = R * U := by
    change K * (B * U) = K * B * U
    rw [mul_assoc]
  exact ⟨hV, by rw [effectiveMarked, hVK, hKV]⟩

theorem effective_fields_norm_le {m τ c : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hc : 0 < c) (U : UnitTorusOperator)
    (hU : ∀ f k, @inner ℂ _ _ (U f) k = @inner ℂ _ _ f (U k))
    (hGap : ∀ f : UnitTorusDomain, c * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (@inner ℂ _ _ (f : UnitTorusL2) (screenedOperator m τ hm hτ U f)).re) :
    let K := cutoffGreen m τ hm hτ
    ‖effectivePotential K U‖ ≤ ‖U‖ + ‖U‖ ^ 2 * c⁻¹ ∧
      ‖effectiveMarked K U‖ ≤ (1 + ‖U‖ * c⁻¹) ^ 2 := by
  let K := cutoffGreen m τ hm hτ
  let R := screenedInverse m τ hm hτ U
  have hNorm : ‖R‖ ≤ c⁻¹ := (screenedInverse_of_positive_gap hm hτ hc U hU hGap).2
  have hEq := effective_fields_eq_of_screenedInverse hm hτ
    (screenedFactor_isUnit_of_positive_gap hm hτ hc U hU hGap)
  change effectivePotential K U = _ ∧ effectiveMarked K U = _ at hEq
  change ‖effectivePotential K U‖ ≤ _ ∧ ‖effectiveMarked K U‖ ≤ _
  rw [hEq.1, hEq.2]
  have hUR : ‖U * R‖ ≤ ‖U‖ * c⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
  have hRU : ‖R * U‖ ≤ ‖U‖ * c⁻¹ :=
    (norm_mul_le _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
  have h₁ (S : UnitTorusOperator) (hS : ‖S‖ ≤ ‖U‖ * c⁻¹) :
      ‖1 + S‖ ≤ 1 + ‖U‖ * c⁻¹ :=
    (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hS)
  constructor
  · calc
      _ ≤ ‖U‖ + ‖U * R‖ * ‖U‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
      _ ≤ ‖U‖ + (‖U‖ * c⁻¹) * ‖U‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_right hUR (norm_nonneg _)) _
      _ = _ := by ring
  · rw [pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul (h₁ _ hUR) (h₁ _ hRU) (norm_nonneg _) (by positivity))

end FixedMass
