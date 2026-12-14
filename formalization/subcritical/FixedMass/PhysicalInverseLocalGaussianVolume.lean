import FixedMass.PhysicalInverseLocalGaussianDirection
import FixedMass.ScreeningPeriodicGrid
import FixedMass.ScreeningRareSupport

/-! Uniform variance of the localized Gaussian coordinate and the
volume factor for the physical comparison region. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalInverseLocalGaussianVolume_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem volumeReal_unitGaugeCube_le (x : UnitTorus) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    (volume : Measure UnitTorus).real (unitGaugeCube x r A) ≤ (r*Real.sqrt A)^4 := by
  have h := unitTorus_volume_closedBall_le x (R := r*Real.sqrt A/2) (by positivity)
  have h' := (measure_mono (unitGaugeCube_subset_closedBall x hr hA)).trans h
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity),show 2*(r*Real.sqrt A/2) = r*Real.sqrt A by ring]

theorem volumeReal_unitGaugeCube_ge (x : UnitTorus) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hSmall : 2*(r*Real.sqrt A/Real.pi) ≤ 1) :
    (2*(r*Real.sqrt A/Real.pi))^4 ≤ (volume : Measure UnitTorus).real (unitGaugeCube x r A) := by
  let b := r*Real.sqrt A/Real.pi
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hRadius : Real.pi^2*b^2/r^2 = A := by
    dsimp only [b]
    rw [div_pow,mul_pow,Real.sq_sqrt hA]
    field_simp [hr.ne',Real.pi_ne_zero]
  have hSub := closedBall_subset_unitGaugeCube x hr hb
  rw [hRadius] at hSub
  have h := ENNReal.toReal_mono (measure_ne_top (volume : Measure UnitTorus) _) (measure_mono hSub)
  rw [unitTorus_volume_closedBall x hb,min_eq_right hSmall,ENNReal.toReal_ofReal (by positivity)] at h
  exact h

theorem norm_sq_localGaugeCubeGaussianDirection_bounds (x : UnitTorus) {r A : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hSmall : 2*(r*Real.sqrt A/Real.pi) ≤ 1) :
    let c := localCubeGaussianDirection r (unitGaugeCube x r A) (measurableSet_unitGaugeCube _ _ _)
    (2*Real.sqrt A/Real.pi)^4 ≤ ‖c‖^2 ∧ ‖c‖^2 ≤ (Real.sqrt A)^4 := by
  intro c
  rw [show ‖c‖^2 = r⁻¹^4*(volume : Measure UnitTorus).real (unitGaugeCube x r A) from
    norm_sq_localCubeGaussianDirection r (unitGaugeCube x r A) (measurableSet_unitGaugeCube _ _ _)]
  have hUp := mul_le_mul_of_nonneg_left (volumeReal_unitGaugeCube_le x hr hA.le)
    (pow_nonneg (inv_nonneg.mpr hr.le) 4)
  have hLo := mul_le_mul_of_nonneg_left (volumeReal_unitGaugeCube_ge x hr hA.le hSmall)
    (pow_nonneg (inv_nonneg.mpr hr.le) 4)
  constructor
  · refine (le_of_eq ?_).trans hLo
    field_simp [hr.ne',Real.pi_ne_zero]
    ring
  · refine hUp.trans_eq ?_
    rw [← mul_pow,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

end FixedMass
