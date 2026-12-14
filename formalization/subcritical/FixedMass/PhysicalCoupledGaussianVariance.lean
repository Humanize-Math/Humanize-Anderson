import FixedMass.PhysicalPairedGaussianDirection
import FixedMass.ScreeningRareSupport

/-! The shared Gaussian coordinate for the actual local ball has
uniform positive lower and finite upper variance. -/

open Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledGaussianVariance_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem pairedLocalBallGaussian_variance_bounds
    (z : UnitTorus) {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hSmall : 2*(b*r) ≤ 1)
    (A : Set UnitTorus) (hA : MeasurableSet A) :
    let T := closedBall z (b*r)
    let hT : MeasurableSet T := measurableSet_closedBall
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let v := ((‖c‖^2)⁻¹).toNNReal
    0 < (volume : Measure UnitTorus).real T ∧
      (2*(2*b)^4)⁻¹ ≤ (v : ℝ) ∧ (v : ℝ) ≤ ((2*b)^4)⁻¹ := by
  intro T hT c v
  have hVol : (volume : Measure UnitTorus).real T = (2*(b*r))^4 := by
    rw [Measure.real_def]
    change ((volume : Measure UnitTorus) (closedBall z (b*r))).toReal = _
    rw [unitTorus_volume_closedBall z (mul_nonneg hb.le hr.le),min_eq_right hSmall,
      ENNReal.toReal_ofReal (by positivity)]
  have hVolPos : 0 < (volume : Measure UnitTorus).real T := hVol.symm ▸ (by positivity)
  have hInter : (volume : Measure UnitTorus).real (A∩T) ≤ (volume : Measure UnitTorus).real T :=
    measureReal_mono inter_subset_right
  have hI₀ : 0 ≤ (volume : Measure UnitTorus).real (A∩T) := ENNReal.toReal_nonneg
  have hNorm := norm_sq_pairedLocalCubeGaussianDirection r A T hA hT
  change ‖c‖^2 = _ at hNorm
  have hProd : r⁻¹^4*(volume : Measure UnitTorus).real T = (2*b)^4 := by
    rw [hVol]
    field_simp [hr.ne']
    ring
  have hLo : (2*b)^4 ≤ ‖c‖^2 := by
    rw [hNorm,← hProd,mul_add]
    exact le_add_of_nonneg_right (by positivity)
  have hUp : ‖c‖^2 ≤ 2*(2*b)^4 := by
    rw [hNorm,← hProd,mul_add]
    nlinarith only [mul_le_mul_of_nonneg_left hInter (pow_nonneg (inv_nonneg.mpr hr.le) 4)]
  have hPos : 0 < ‖c‖^2 := (by positivity : 0 < (2*b)^4).trans_le hLo
  have hV : (v : ℝ) = (‖c‖^2)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hPos.le)
  refine ⟨hVolPos,?_,?_⟩
  · rw [hV]
    exact inv_le_inv₀ (lt_of_lt_of_le hPos hUp) hPos |>.mpr hUp
  · rw [hV]
    exact inv_le_inv₀ hPos (by positivity) |>.mpr hLo

end
end FixedMass
