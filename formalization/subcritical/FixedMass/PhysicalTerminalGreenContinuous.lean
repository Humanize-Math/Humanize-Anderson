import FixedMass.PhysicalTerminalMovingSmoothCumulants
import FixedMass.PhysicalTerminalFourierDiagonal

/-! The Green image of a native smooth source is the absolutely
convergent continuous Fourier synthesis of its physical coefficients. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate ContDiff FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalGreenContinuous_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitTorusContinuousFourierMode (i : Grid 4) : C(UnitTorus, ℂ) :=
  ⟨torusOperatorModeFn 1 i,(lipschitzWith_torusOperatorModeFn i).continuous⟩

theorem torusInitialDataL2_unitTorusContinuousFourierMode (i : Grid 4) :
    torusInitialDataL2 (unitTorusContinuousFourierMode i) = torusOperatorMode 1 i := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (unitTorusContinuousFourierMode i)).trans (torusOperatorMode_coe (L := 1) i).symm

def unitNativeGreenFourierCoefficient (m : ℝ) (hm : 0 < m) (F : C(UnitTorus, ℂ)) (i : Grid 4) : ℂ :=
  (torusOperatorFourierBasis 1).repr (bareGreen m hm (torusInitialDataL2 F)) i

theorem summable_unitNativeGreenFourierCoefficient_norm {m : ℝ} (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    Summable (fun i ↦ ‖unitNativeGreenFourierCoefficient m hm F i‖) := by
  let c := unitNativeGreenFourierCoefficient m hm F
  by_cases hn : ∀ i, c i = 0
  · exact summable_zero.congr fun i ↦ by change 0 = ‖c i‖; simp only [hn i,norm_zero]
  · push_neg at hn
    obtain ⟨j,hj⟩ := hn
    have hPair : Summable (fun p : Grid 4 × Grid 4 ↦ ‖conj (c p.1)*c p.2‖) :=
      summable_native_green_modePair_abs hm F hF
    have hInj : Injective (fun i : Grid 4 ↦ (i,j)) := fun _ _ h ↦ congrArg Prod.fst h
    have h := (hPair.comp_injective hInj).mul_right (‖c j‖)⁻¹
    exact h.congr fun i ↦ by
      change ‖conj (c i)*c j‖ * ‖c j‖⁻¹ = ‖c i‖
      rw [norm_mul,Complex.norm_conj,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hj),mul_one]

def unitNativeGreenContinuous (m : ℝ) (hm : 0 < m) (F : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  ∑' i, unitNativeGreenFourierCoefficient m hm F i • unitTorusContinuousFourierMode i

theorem hasSum_unitNativeGreenContinuous {m : ℝ} (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    HasSum (fun i ↦ unitNativeGreenFourierCoefficient m hm F i • unitTorusContinuousFourierMode i)
      (unitNativeGreenContinuous m hm F) := by
  refine (Summable.of_norm_bounded _ (summable_unitNativeGreenFourierCoefficient_norm hm F hF) fun i ↦ ?_).hasSum
  rw [norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ ?_)
  exact (norm_unitTorusOperatorModeFn i x).le

theorem torusInitialDataL2_unitNativeGreenContinuous {m : ℝ} (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    torusInitialDataL2 (unitNativeGreenContinuous m hm F) = bareGreen m hm (torusInitialDataL2 F) := by
  have h := (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℂ).hasSum
    (hasSum_unitNativeGreenContinuous hm F hF)
  have hA : HasSum (fun i ↦ unitNativeGreenFourierCoefficient m hm F i • torusOperatorMode 1 i)
      (torusInitialDataL2 (unitNativeGreenContinuous m hm F)) := h.congr_fun fun i ↦ by
    rw [map_smul]
    change (unitNativeGreenFourierCoefficient m hm F i) • _ =
      (unitNativeGreenFourierCoefficient m hm F i) • torusOperatorMode 1 i
    rw [← torusInitialDataL2_unitTorusContinuousFourierMode]
  exact hA.unique (by
    simpa only [unitNativeGreenFourierCoefficient,torusOperatorFourierBasis_apply] using
      (torusOperatorFourierBasis 1).hasSum_repr (bareGreen m hm (torusInitialDataL2 F)))

theorem ae_unitNativeGreenContinuous_eq {m : ℝ} (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    (unitNativeGreenContinuous m hm F : UnitTorus → ℂ) =ᵐ[(volume : Measure UnitTorus)]
      (bareGreen m hm (torusInitialDataL2 F) : UnitTorus → ℂ) := by
  have h := (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (unitNativeGreenContinuous m hm F)).symm
  change (unitNativeGreenContinuous m hm F : UnitTorus → ℂ) =ᵐ[volume]
    (torusInitialDataL2 (unitNativeGreenContinuous m hm F) : UnitTorus → ℂ) at h
  rw [torusInitialDataL2_unitNativeGreenContinuous hm F hF] at h
  exact h

end
end FixedMass
