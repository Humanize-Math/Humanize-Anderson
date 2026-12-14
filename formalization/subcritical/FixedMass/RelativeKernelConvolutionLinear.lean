import FixedMass.RelativeKernelConvolutionAlgebra

/-! Linearity and reflection of the weighted relative convolution
used to split the physical mean source into its diagonal terms. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem relativeKernelConvolution_add_right {n : ℕ} {F G H : (Fin n → UnitTorus) → ℂ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    relativeKernelConvolution F (fun z ↦ G z+H z) = fun z ↦
      relativeKernelConvolution F G z+relativeKernelConvolution F H z := by
  funext z
  have h (U : (Fin n → UnitTorus) → ℂ) (hU : Continuous U) : Integrable (fun y ↦ F (z-y)*U y) :=
    ((hF.comp (continuous_const.sub continuous_id)).mul hU).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold relativeKernelConvolution
  simp_rw [mul_add]
  exact integral_add (h G hG) (h H hH)

theorem relativeKernelConvolution_add_left {n : ℕ} {F G H : (Fin n → UnitTorus) → ℂ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    relativeKernelConvolution (fun z ↦ F z+G z) H = fun z ↦
      relativeKernelConvolution F H z+relativeKernelConvolution G H z := by
  rw [relativeKernelConvolution_comm (fun z ↦ F z+G z) H,relativeKernelConvolution_add_right hH hF hG,
    relativeKernelConvolution_comm H F,relativeKernelConvolution_comm H G]

theorem relativeKernelConvolution_even {n : ℕ} {F G : (Fin n → UnitTorus) → ℂ}
    (hF : ∀ z, F (-z) = F z) (hG : ∀ z, G (-z) = G z) (z : Fin n → UnitTorus) :
    relativeKernelConvolution F G (-z) = relativeKernelConvolution F G z := by
  let e := MeasurableEquiv.neg (Fin n → UnitTorus)
  have he : MeasurePreserving e volume volume := volume_preserving_pi (fun _ ↦ measurePreserving_unitTorus_neg)
  have h := he.integral_comp' (fun y ↦ F (-z-y)*G y)
  change (∫ y,F (-z-(-y))*G (-y)) = ∫ y,F (-z-y)*G y at h
  unfold relativeKernelConvolution
  rw [← h]
  exact integral_congr_ae (.of_forall fun y ↦ by
    change F (-z-(-y))*G (-y) = F (z-y)*G y
    rw [show -z-(-y) = -(z-y) by abel,hF,hG])

theorem uvWeightedL1_add_le_continuous {n : ℕ} {r : ℝ} (hr : 0 < r) (p : ℕ)
    {F G : (Fin n → UnitTorus) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    uvWeightedL1 volume (uvScaledExteriorWeight r p) (fun z ↦ F z+G z) ≤
      uvWeightedL1 volume (uvScaledExteriorWeight r p) F + uvWeightedL1 volume (uvScaledExteriorWeight r p) G := by
  let Z := Fin n → UnitTorus
  let w := uvScaledExteriorWeight (n := n) (L := 1) r p
  have hW : Continuous w := uvScaledExteriorWeight_continuous r p 1
  have hI {J : Z → ℂ} (hJ : Continuous J) : Integrable (fun z ↦ w z*‖J z‖) :=
    (hW.mul hJ.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z,w z*‖F z+G z‖) ≤ (∫ z,w z*‖F z‖)+(∫ z,w z*‖G z‖)
  rw [← integral_add (hI hF) (hI hG)]
  exact integral_mono (hI (hF.add hG)) ((hI hF).add (hI hG)) fun z ↦
    (mul_le_mul_of_nonneg_left (norm_add_le (F z) (G z))
      (zero_le_one.trans (uvScaledExteriorWeight_one_le hr p z))).trans_eq (mul_add _ _ _)

end FixedMass
