import FixedMass.RareGlobalIntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Positive shifted powers give legitimate L² tests for the nonlinear
Sobolev proof of the Bessel Lᵖ gain. -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

def rareShiftPower (a β t : ℝ) : ℝ := (a+t)^β-a^β

def rareShiftPowerSlope (a β t : ℝ) : ℝ := β*(a+t)^(β-1)

theorem rareShiftPower_hasDerivAt {a β t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (rareShiftPower a β) (rareShiftPowerSlope a β t) t := by
  have hA : HasDerivAt (fun s : ℝ => a+s) 1 t := (hasDerivAt_id t).const_add a
  have hPos : 0 < a+t := add_pos_of_pos_of_nonneg ha ht
  have h := (Real.hasDerivAt_rpow_const (p := β) (.inl hPos.ne')).comp t hA
  simpa only [rareShiftPower,rareShiftPowerSlope,Function.comp_def,mul_one] using h.sub_const (a^β)

theorem rareShiftPower_nonneg {a β t : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    0 ≤ rareShiftPower a β t :=
  sub_nonneg.mpr (Real.rpow_le_rpow ha.le (le_add_of_nonneg_right ht) hβ)

theorem rareShiftPowerSlope_bounds {a β t : ℝ} (ha : 0 < a)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) :
    0 ≤ rareShiftPowerSlope a β t ∧ rareShiftPowerSlope a β t ≤ β*a^(β-1) := by
  refine ⟨mul_nonneg hβ (Real.rpow_nonneg (add_nonneg ha.le ht) _),?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ha (le_add_of_nonneg_right ht) (sub_nonpos.mpr hβ₁)) hβ

theorem rareShiftPower_le_linear {a β t : ℝ} (ha : 0 < a)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) :
    rareShiftPower a β t ≤ (β*a^(β-1))*t := by
  have hMean := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := rareShiftPower a β) (f' := rareShiftPowerSlope a β) (a := 0) (b := t) (C := β*a^(β-1))
    (fun s hs => (rareShiftPower_hasDerivAt ha hs.1).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_of_nonneg (rareShiftPowerSlope_bounds ha hβ hβ₁ hs.1).1]
      exact (rareShiftPowerSlope_bounds ha hβ hβ₁ hs.1).2) t ⟨ht,le_rfl⟩
  rw [show rareShiftPower a β 0 = 0 by simp [rareShiftPower],sub_zero,
    Real.norm_of_nonneg (rareShiftPower_nonneg ha hβ ht),sub_zero] at hMean
  exact hMean

theorem rareShiftPower_le_power {a β t : ℝ} (ha : 0 < a)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) :
    rareShiftPower a β t ≤ (2 : ℝ)^β*t^β := by
  by_cases h : a ≤ t
  · have hAdd : a+t ≤ 2*t := by linarith only [h]
    refine (sub_le_self _ (Real.rpow_nonneg ha.le _)).trans ?_
    exact (Real.rpow_le_rpow (add_nonneg ha.le ht) hAdd hβ.le).trans_eq
      (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht)
  · by_cases ht₀ : t = 0
    · subst t
      simp [rareShiftPower,hβ.ne']
    · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht₀)
      have hR := Real.rpow_le_rpow_of_nonpos ht' (le_of_not_ge h) (sub_nonpos.mpr hβ₁)
      have hC : β*a^(β-1) ≤ t^(β-1) :=
        (mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hβ₁).trans hR
      have hT : t^(β-1)*t = t^β := by
        calc
          _ = t^(β-1)*t^(1 : ℝ) := congrArg (t^(β-1) * ·) (Real.rpow_one t).symm
          _ = _ := by rw [← Real.rpow_add ht',sub_add_cancel]
      calc
        rareShiftPower a β t ≤ (β*a^(β-1))*t := rareShiftPower_le_linear ha hβ.le hβ₁ ht
        _ ≤ t^(β-1)*t := mul_le_mul_of_nonneg_right hC ht
        _ = t^β := hT
        _ ≤ (2 : ℝ)^β*t^β := le_mul_of_one_le_left (Real.rpow_nonneg ht _)
          (Real.one_le_rpow (by norm_num) hβ.le)

theorem rareShiftPower_contDiff_comp {a β : ℝ} (ha : 0 < a) {v : Coordinates 4 → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv₀ : ∀ x, 0 ≤ v x) :
    ContDiff ℝ ∞ (rareShiftPower a β ∘ v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hA : ContDiff ℝ ∞ (fun x => a+v x) := contDiff_const.add hv
  have hPos : 0 < a+v x := add_pos_of_pos_of_nonneg ha (hv₀ x)
  have hPow := (Real.contDiffAt_rpow_const_of_ne (p := β) (n := ∞) hPos.ne').comp x hA.contDiffAt
  exact hPow.sub contDiffAt_const

theorem rareDirectionalDerivative_shiftPower {a β : ℝ} (ha : 0 < a) {v : Coordinates 4 → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv₀ : ∀ x, 0 ≤ v x) (d x : Coordinates 4) :
    rareDirectionalDerivative d (rareShiftPower a β ∘ v) x =
      rareShiftPowerSlope a β (v x)*rareDirectionalDerivative d v x := by
  have h := (rareShiftPower_hasDerivAt (β := β) ha (hv₀ x)).comp_hasFDerivAt x
    ((hv.differentiable (by simp) x).hasFDerivAt)
  rw [rareDirectionalDerivative,h.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

theorem memLp_shiftPower_two {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {v : Coordinates 4 → ℝ} (hv : ContDiff ℝ ∞ v) (hv₀ : ∀ x, 0 ≤ v x)
    (hv₂ : MemLp v 2 volume) : MemLp (rareShiftPower a β ∘ v) 2 volume := by
  have hC : 0 ≤ β*a^(β-1) := mul_nonneg hβ (Real.rpow_nonneg ha.le _)
  refine (hv₂.const_mul (β*a^(β-1))).mono'
    (rareShiftPower_contDiff_comp ha hv hv₀).continuous.aestronglyMeasurable (.of_forall fun x => ?_)
  change ‖rareShiftPower a β (v x)‖ ≤ (β*a^(β-1))*v x
  rw [Real.norm_of_nonneg (rareShiftPower_nonneg ha hβ (hv₀ x))]
  exact rareShiftPower_le_linear ha hβ hβ₁ (hv₀ x)

theorem memLp_directional_shiftPower_two {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {v : Coordinates 4 → ℝ} (hv : ContDiff ℝ ∞ v) (hv₀ : ∀ x, 0 ≤ v x)
    (d : Coordinates 4) (hv₂ : MemLp (rareDirectionalDerivative d v) 2 volume) :
    MemLp (rareDirectionalDerivative d (rareShiftPower a β ∘ v)) 2 volume := by
  have hC : 0 ≤ β*a^(β-1) := mul_nonneg hβ (Real.rpow_nonneg ha.le _)
  refine (hv₂.norm.const_mul (β*a^(β-1))).mono'
    (rareDirectionalDerivative_contDiff (rareShiftPower_contDiff_comp ha hv hv₀) d).continuous.aestronglyMeasurable
      (.of_forall fun x => ?_)
  change ‖rareDirectionalDerivative d (rareShiftPower a β ∘ v) x‖ ≤
    (β*a^(β-1))*‖rareDirectionalDerivative d v x‖
  rw [rareDirectionalDerivative_shiftPower ha hv hv₀,norm_mul,Real.norm_of_nonneg
    (rareShiftPowerSlope_bounds ha hβ hβ₁ (hv₀ x)).1]
  exact mul_le_mul_of_nonneg_right (rareShiftPowerSlope_bounds ha hβ hβ₁ (hv₀ x)).2 (norm_nonneg _)

theorem rareShiftPowerSlope_square_relation {a r t : ℝ} (ha : 0 < a)
    (hr : 1 < r) (ht : 0 ≤ t) :
    (rareShiftPowerSlope a (r/2) t)^2 =
      (r^2/(4*(r-1)))*rareShiftPowerSlope a (r-1) t := by
  have hPos : 0 < a+t := add_pos_of_pos_of_nonneg ha ht
  have hExp : ((a+t)^(r/2-1))^2 = (a+t)^((r-1)-1) := by
    rw [pow_two,← Real.rpow_add hPos]
    congr 1
    ring
  unfold rareShiftPowerSlope
  rw [mul_pow,hExp]
  field_simp [sub_ne_zero.mpr hr.ne']
  ring

end FixedMass
