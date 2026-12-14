import FixedMass.Talenti

/-! Normalize a strict Sobolev test in L² on Euclidean space.
Both sides of the strict inequality are homogeneous of degree two. -/

open MeasureTheory PAM4D
open scoped ContDiff

namespace FixedMass

theorem talenti_normalize {C : ℝ} {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u)
    (hlt : gradientEnergy4 (talentiPartial u) < C * Real.sqrt (∫ x, (u x)^4)) :
    ∃ w : Coordinates 4 → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∫ x, (w x)^2) = 1 ∧ 0 < Real.sqrt (∫ x, (w x)^4) ∧
      gradientEnergy4 (talentiPartial w) < C * Real.sqrt (∫ x, (w x)^4) := by
  have hE : 0 ≤ gradientEnergy4 (talentiPartial u) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : 0 < Real.sqrt (∫ x, (u x)^4) := by
    by_contra! h
    rw [le_antisymm h (Real.sqrt_nonneg _), mul_zero] at hlt
    exact not_lt_of_ge hE hlt
  have h2 : 0 < ∫ x, (u x)^2 := by
    have hi : Integrable (fun x ↦ (u x)^2) :=
      (hu.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa only [pow_two, Pi.mul_apply] using hc.mul_right (f' := u))
    refine lt_of_le_of_ne (integral_nonneg (fun x ↦ sq_nonneg (u x))) ?_
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ sq_nonneg (u x)) hi).mp hz.symm
    have hz4 : (∫ x, (u x)^4) = 0 := by
      refine (integral_congr_ae (g := fun _ ↦ (0:ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [hae] with x hx
      change (u x)^2 = 0 at hx
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hx, zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [hz4, Real.sqrt_zero] at h4
    exact lt_irrefl _ h4
  let r := (Real.sqrt (∫ x, (u x)^2))⁻¹
  let w (x : Coordinates 4) := r * u x
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr h2)
  have hN : (∫ x, (w x)^2) = 1 := by
    simp_rw [w, mul_pow, integral_const_mul]
    rw [show r^2 = (∫ x, (u x)^2)⁻¹ by
      rw [show r = (Real.sqrt (∫ x, (u x)^2))⁻¹ from rfl, inv_pow, Real.sq_sqrt h2.le],
      inv_mul_cancel₀ h2.ne']
  have hS : Real.sqrt (∫ x, (w x)^4) = r^2 * Real.sqrt (∫ x, (u x)^4) := by
    simp_rw [w, mul_pow, integral_const_mul]
    rw [Real.sqrt_mul (by positivity : 0 ≤ r^4),
      show r^4 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hD (i : Fin 4) (x : Coordinates 4) :
      talentiPartial w i x = r * talentiPartial u i x := by
    unfold talentiPartial w
    rw [fderiv_const_mul (hu.differentiable (by simp) x)]
    rfl
  have hG : gradientEnergy4 (talentiPartial w) = r^2 * gradientEnergy4 (talentiPartial u) := by
    simp_rw [gradientEnergy4, hD, mul_pow, integral_const_mul, Finset.mul_sum]
  refine ⟨w, contDiff_const.mul hu, hc.mul_left (f := fun _ ↦ r), hN, ?_, ?_⟩
  · rw [hS]
    exact mul_pos (sq_pos_of_pos hr) h4
  · rw [hG, hS, mul_left_comm C]
    exact mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hr)

end FixedMass
