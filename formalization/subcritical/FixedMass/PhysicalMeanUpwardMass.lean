import FixedMass.PhysicalMarkedTreeMass
import FixedMass.PhysicalMeanUpwardDiagonal
import PAM4D.TaggedActualMeanUpward

/-! The covariance-to-mean zero mode is its explicit diagonal
coefficient plus a controlled contribution from the projected covariance. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMeanUpwardMass (m α r : ℝ) (F : (Fin 3 → UnitTorus) → ℂ) : ℂ :=
  (r^2 : ℝ) * ∫ z,physicalResidualConnector m α (r^2) (z 0-z 1)*F z

set_option maxHeartbeats 850000 in
theorem physicalMeanUpwardMass_diagonal_eq {m α r : ℝ}
    (hα : 0 < α) (hα' : α < 1 / 2) (hr : 0 < r) (b : ℂ) :
    physicalMeanUpwardMass m α r (fun z ↦ b*(compactDiagonalProfile4 1 (α*r^2) z : ℂ)) =
      (Real.exp (-(m*r^2)) : ℂ)*(taggedHeatJ 1 (r^2) : ℂ)*b := by
  have h := taggedActualMeanUpwardMass4_diagonal (L := 1) hα hα' hr (m : ℂ) b
  rw [show -(m : ℂ)*(r^2 : ℝ) = -((m : ℂ)*(r^2 : ℝ)) by ring] at h
  simpa only [physicalMeanUpwardMass,taggedActualMeanUpwardMass4,taggedCovarianceDiagonalDensity4,
    physicalResidualConnector_eq_tagged,Complex.real_smul,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_mul] using h

set_option maxHeartbeats 1000000 in
theorem exists_physicalMeanUpwardMass_defect_le {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      ∀ (F : (Fin 3 → UnitTorus) → ℂ), Integrable F →
      ‖physicalMeanUpwardMass m α r F - (Real.exp (-(m*r^2)) : ℂ)*(taggedHeatJ 1 (r^2) : ℂ)*(∫ z,F z)‖ ≤
        C * ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*r^2) F) := by
  obtain ⟨C,hC,h⟩ := exists_physicalConnectorMass_bound hα.le hα₁
  refine ⟨C,hC,?_⟩
  intro m r hm hr hr₁ F hF
  let t := α*r^2
  let Z := removeCumulantDiagonal t F
  let b := ∫ z,F z
  let K (z : Fin 3 → UnitTorus) := physicalResidualConnector m α (r^2) (z 0-z 1)
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have hα' : α < 1 / 2 := by linarith
  let Q (z : Fin 3 → UnitTorus) := b*(compactDiagonalProfile4 1 t z : ℂ)
  have hQ : Integrable Q := (compactDiagonalProfile4_integrable_mass 1 ht).1.ofReal.const_mul b
  have hZ : Integrable Z := hF.sub hQ
  have hK : Continuous K := (continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (sq_pos_of_pos hr))))).comp
      ((continuous_apply 0).sub (continuous_apply 1))
  obtain ⟨D,hD⟩ := (isCompact_range hK.norm).bddAbove
  have hI (J : (Fin 3 → UnitTorus) → ℂ) (hJ : Integrable J) : Integrable (fun z ↦ K z*J z) :=
    (hJ.norm.const_mul D).mono' (hK.measurable.aestronglyMeasurable.mul hJ.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        change ‖K z*J z‖ ≤ D*‖J z‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hD (mem_range_self z)) (norm_nonneg _))
  have hDiff : physicalMeanUpwardMass m α r F - physicalMeanUpwardMass m α r Q =
      physicalMeanUpwardMass m α r Z := by
    change ((r^2:ℝ):ℂ)*(∫ z,K z*F z)-((r^2:ℝ):ℂ)*(∫ z,K z*Q z) =
      ((r^2:ℝ):ℂ)*(∫ z,K z*(F z-Q z))
    simp_rw [mul_sub]
    rw [integral_sub (hI F hF) (hI Q hQ)]
    ring
  rw [← physicalMeanUpwardMass_diagonal_eq hα hα' hr b,hDiff]
  have hBound := h hm hr hr₁ 0 1 Z hZ
  change ‖((r^2:ℝ):ℂ)*(∫ z,K z*Z z)‖ ≤ C*scaledCumulantNorm (4-2*(2:ℤ)) r Z
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hBound (sq_nonneg r)).trans_eq ?_
  unfold scaledCumulantNorm
  norm_num only [Nat.cast_ofNat,zpow_zero]
  have hCancel : r^2*r^(-2:ℤ) = 1 := by rw [zpow_neg,zpow_ofNat,mul_inv_cancel₀ (pow_ne_zero _ hr.ne')]
  calc
    _ = C*(r^2*r^(-2:ℤ))*(∫ z,uvScaledExteriorWeight r 8 z*‖Z z‖) := by ring
    _ = _ := by rw [hCancel]; ring

end FixedMass

