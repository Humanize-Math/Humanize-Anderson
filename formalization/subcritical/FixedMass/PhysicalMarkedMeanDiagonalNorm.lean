import FixedMass.PhysicalMarkedMeanDaughterNorm
import FixedMass.PhysicalMarkedMeanShape

/-! Uniform weighted norm of the marked two-endpoint heat diagonal. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_markedMeanDiagonal_anchoredNorm_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type*} [Fintype I] (e : I ≃ Fin 2) {r : ℝ},
      0 < r → ∀ j : ℂ,
      endpointAnchoredNorm r 8 (fun x : I → UnitTorus => j*wilsonFullHeatDiagonal (α*r^2) x) ≤ ENNReal.ofReal (C*‖j‖) := by
  obtain ⟨D,hD,hHeat⟩ := compactTorusHeat4_scaled_weighted 8
  let C := D*(1+Real.sqrt (2*α))^8
  have hC : 0 ≤ C := mul_nonneg hD (pow_nonneg (by positivity) _)
  refine ⟨C,hC,?_⟩
  intro I _ e r hr j
  let t := α*r^2
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  let F (x : I → UnitTorus) := j*wilsonFullHeatDiagonal t x
  have hF : Continuous F := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hS (a : UnitTorus) (z : I → UnitTorus) : F (fun q => a+z q) = F z :=
    congrArg (j*·) (wilsonFullHeatDiagonal_stationary t a z)
  have hNorm := endpointMarkedNorm_eq_scaledCumulantNorm hr 1 F e hF hS
  have hScale : markedAritySpatialScale r 1 = 1 := by rw [markedAritySpatialScale_eq hr]; norm_num
  rw [hScale,one_mul] at hNorm
  have hNorm' : endpointAnchoredNorm r 8 F = ENNReal.ofReal
      (scaledCumulantNorm 0 r (fun z : Fin 1 → UnitTorus => j*(compactDiagonalProfile4 1 t z:ℝ))) := by
    have hEq : (fun z : Fin 1 → UnitTorus => F (Fin.cons 0 z ∘ e)) =
        fun z => j*(compactDiagonalProfile4 1 t z:ℝ) := by
      funext z
      dsimp only [F]
      rw [wilsonFullHeatDiagonal_relative_eq]
    rw [hEq] at hNorm
    exact hNorm
  change endpointAnchoredNorm r 8 F ≤ _
  rw [hNorm']
  apply ENNReal.ofReal_le_ofReal
  let W (y : UnitTorus) := uvScaledRelativeWeight r 8 y*compactTorusHeat4 1 (t+t) y
  let E := MeasurableEquiv.funUnique (Fin 1) UnitTorus
  have he : MeasurePreserving E volume volume :=
    measurePreserving_funUnique (volume : Measure UnitTorus) (Fin 1)
  have hEq : scaledCumulantNorm 0 r (fun z : Fin 1 → UnitTorus => j*(compactDiagonalProfile4 1 t z:ℝ)) =
      ‖j‖*∫ y,W y := by
    simp only [scaledCumulantNorm,zpow_zero,one_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg 1 t _),uvScaledExteriorWeight_oneSlot_eq,
      compactDiagonalProfile4_oneSlot_eq ht]
    have hI := he.integral_comp' (fun y => ‖j‖*W y)
    have hI' := hI.trans (integral_const_mul ‖j‖ W)
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans hI'
    change uvScaledRelativeWeight r 8 (z 0)*(‖j‖*‖compactTorusHeat4 1 (t+t) (z 0)‖) =
      ‖j‖*(uvScaledRelativeWeight r 8 (z 0)*compactTorusHeat4 1 (t+t) (z 0))
    have hPos : 0 ≤ compactTorusHeat4 1 (t+t) (z 0) := periodHeat4Real_nonneg _ _ _
    rw [Real.norm_of_nonneg hPos]
    ring
  have hSq : Real.sqrt (t+t)/r = Real.sqrt (2*α) := by
    rw [show t+t=(2*α)*r^2 by dsimp only [t]; ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le,
      mul_div_cancel_right₀ _ hr.ne']
  have hMass : (∫ y,W y) ≤ C := by
    simpa only [W,C,hSq] using hHeat hr (add_pos ht ht)
  rw [hEq]
  exact (mul_le_mul_of_nonneg_left hMass (norm_nonneg j)).trans_eq (mul_comm _ _)

end FixedMass
