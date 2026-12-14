import FixedMass.PhysicalMarkedMeanForm
import FixedMass.CumulantWeightedTransport

/-! Equality between the one-variable marked mean projection and
the normalized physical relative-coordinate profile. -/

open Function MeasureTheory PAM4D
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem uvScaledExteriorWeight_oneSlot_eq (r : ℝ) (p : ℕ) (z : Fin 1 → UnitTorus) :
    uvScaledExteriorWeight r p z = uvScaledRelativeWeight r p (z 0) := by
  let b := Fin.cons (α := fun _ => UnitTorus) 0 z
  have hDiam : uvVertexDiameter b = dist (z 0) 0 := by
    apply le_antisymm
    · apply Finset.sup'_le
      rintro ⟨i,j⟩ _
      fin_cases i <;> fin_cases j <;> simp [b,dist_comm (0:UnitTorus) (z 0)]
    · exact Finset.le_sup' (fun p : Fin 2 × Fin 2 => dist (b p.1) (b p.2)) (Finset.mem_univ (1,0))
  unfold uvScaledExteriorWeight uvScaledRelativeWeight
  rw [hDiam]

theorem compactDiagonalProfile4_oneSlot_eq {t : ℝ} (ht : 0 < t) (z : Fin 1 → UnitTorus) :
    compactDiagonalProfile4 1 t z = compactTorusHeat4 1 (t+t) (z 0) := by
  unfold compactDiagonalProfile4
  have h := compactTorusHeat4_semigroup 1 ht ht (z 0) (0:UnitTorus)
  rw [sub_zero] at h
  rw [← h]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [Fin.prod_univ_one,sub_zero,mul_comm]

set_option maxHeartbeats 1300000 in
theorem scaledCumulantNorm_projected_markedMean_eq {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {t r : ℝ} (ht : 0 < t) (A : Ω → UnitTorusOperator) :
    let F (y : UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (A ω) (0,y) ∂P
    scaledCumulantNorm 0 r (removeCumulantDiagonal t
      (physicalRelativeCumulant P ht (fun _ : Fin 1 => A) physicalMeanEndpointOrder)) =
      ∫ y,uvScaledRelativeWeight r 8 y*‖F y-(∫ z,F z)*(compactTorusHeat4 1 (t+t) y:ℝ)‖ := by
  intro F
  let e := MeasurableEquiv.funUnique (Fin 1) UnitTorus
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique (volume : Measure UnitTorus) (Fin 1)
  let G := physicalRelativeCumulant P ht (fun _ : Fin 1 => A) physicalMeanEndpointOrder
  have hG (z : Fin 1 → UnitTorus) : G z = F (z 0) :=
    physicalRelativeCumulant_mean_eq_expectedHeatKernel P ht A z
  have hMass : (∫ z,G z) = ∫ y,F y := by
    simp only [hG]
    exact he.integral_comp' F
  have hMass' : (∫ z : Fin 1 → UnitTorus,F (z 0)) = ∫ y,F y := he.integral_comp' F
  change scaledCumulantNorm 0 r (removeCumulantDiagonal t G) = _
  simp only [scaledCumulantNorm,zpow_zero,one_mul,removeCumulantDiagonal,compactDiagonalProjection4,
    hMass,hMass',hG,uvScaledExteriorWeight_oneSlot_eq,compactDiagonalProfile4_oneSlot_eq ht]
  exact he.integral_comp' (fun y => uvScaledRelativeWeight r 8 y*‖F y-(∫ z,F z)*(compactTorusHeat4 1 (t+t) y:ℝ)‖)

end FixedMass
