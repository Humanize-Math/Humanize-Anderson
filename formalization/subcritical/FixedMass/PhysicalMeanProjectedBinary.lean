import FixedMass.PhysicalMeanQuadraticTransport
import FixedMass.RelativeKernelConvolutionLinear
import FixedMass.ProjectedCumulantJumpDecay
import PAM4D.WilsonProjectedUpward

/-! The projected binary mean source with the three bounds of §4.2:
diagonal square, diagonal times remainder, and the decaying remainder
square. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem ordinaryMeanNorm_eq (r : ℝ) (F : (Fin 1 → UnitTorus) → ℂ) :
    ordinaryCumulantNorm 1 r F = r^2*uvWeightedL1 volume (uvScaledExteriorWeight r 8) F := by
  unfold ordinaryCumulantNorm scaledCumulantNorm uvWeightedL1
  norm_num only [Nat.cast_one,show (4-2*(1 : ℤ)) = 2 by decide,zpow_ofNat]

set_option maxHeartbeats 2300000 in
theorem exists_meanProjectedBinary_transport_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R K : ℝ}, 0 < r → r < R → 0 ≤ K →
      ∀ (F H : (Fin 1 → UnitTorus) → ℂ), Continuous F → Continuous H →
      (∀ z, F (-z) = F z) → (∀ z, H (-z) = H z) →
      uvWeightedL1 volume (uvScaledExteriorWeight r 8) H ≤ K*r^2 →
      let a := r^2*‖∫ z,F z‖
      let Y := ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2) F)
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2)
        (compactRelativeSmoothing4 1 (α*(R^2-r^2))
          (relativeKernelConvolution (relativeKernelConvolution F H) F))) ≤
        C*K*(a^2+a*Y+(r/R)^2*Y^2) := by
  obtain ⟨A,hA,hSqrt⟩ := exists_meanQuadratic_convolution_transport_le hα
  obtain ⟨B,hB,hRem⟩ := projectedCumulant_scaleTransport_of_exact hα 1
  obtain ⟨D,hD,hProj⟩ := scaledCumulantNorm_removeDiagonal_le (n := 1) (L := 1) hα
  obtain ⟨E,hE,hMoment⟩ := compactMixedDiagonalProfile4_weighted_at_scale 8 hα.le
  let C := B*D*(E^2)^2 + B*D*(2*E^2)+D*A
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r R K hr hrR hK F H hF hH hFE hHE hHnorm a Y
  let Z := Fin 1 → UnitTorus
  let t := α*r^2
  let d := α*(R^2-r^2)
  let U (J : Z → ℂ) := uvWeightedL1 volume (uvScaledExteriorWeight r 8) J
  let c := ∫ z,F z
  let P (z : Z) := (compactDiagonalProfile4 1 t z : ℂ)
  let M (z : Z) := c*P z
  let W := removeCumulantDiagonal t F
  let T (f g : Z → ℂ) := relativeKernelConvolution (relativeKernelConvolution f H) g
  let T₀ (z : Z) := (T M M z + T M W z) + T W M z
  let T₁ := T W W
  let F₀ := compactRelativeSmoothing4 1 d T₀
  let F₁ := compactRelativeSmoothing4 1 d T₁
  let p := 4-2*(1 : ℤ)
  have hp : p = 2 := by decide
  have hR : 0 < R := hr.trans hrR
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have hU₀ (f : Z → ℂ) : 0 ≤ U f :=
    integral_nonneg fun z ↦ mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)) (norm_nonneg _)
  have hM : Continuous M := continuous_const.mul (Complex.continuous_ofReal.comp
    (wilsonCompactDiagonalProfile4_continuous ht))
  have hW : Continuous W := wilsonRelativeZeroMass_continuous ht hF
  have hME (z : Z) : M (-z) = M z :=
    congrArg (fun x : ℝ ↦ c*(x : ℂ)) (compactDiagonalProfile4_unit_even t z)
  have hWE (z : Z) : W (-z) = W z := by
    change F (-z)-M (-z) = F z-M z
    rw [hFE,hME]
  have hWMass : (∫ z,W z) = 0 := removeCumulantDiagonal_mass_zero ht
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hMW : F = fun z ↦ M z+W z := by
    funext z
    change F z = c*P z + (F z-c*P z)
    ring
  have hTc {f g : Z → ℂ} (hf : Continuous f) (hg : Continuous g) : Continuous (T f g) :=
    continuous_relativeKernelConvolution (continuous_relativeKernelConvolution hf hH) hg
  have hTe {f g : Z → ℂ} (hf : ∀ z, f (-z) = f z) (hg : ∀ z, g (-z) = g z) (z : Z) :
      T f g (-z) = T f g z := relativeKernelConvolution_even (relativeKernelConvolution_even hf hHE) hg z
  have hT₀ : Continuous T₀ := ((hTc hM hM).add (hTc hM hW)).add (hTc hW hM)
  have hT₁ : Continuous T₁ := hTc hW hW
  have hT₀Even (z : Z) : T₀ (-z) = T₀ z := by simp only [T₀,hTe hME hME,hTe hME hWE,hTe hWE hME]
  have hSmooth {f : Z → ℂ} (hf : Continuous f) : Continuous (compactRelativeSmoothing4 1 d f) :=
    continuous_relativeKernelConvolution (Complex.continuous_ofReal.comp
      (wilsonCompactDiagonalProfile4_continuous hd)) hf
  have hSplit : T F F = fun z ↦ T₀ z+T₁ z := by
    change relativeKernelConvolution (relativeKernelConvolution F H) F = _
    have hL := relativeKernelConvolution_add_left hM hW hH
    have hL' := relativeKernelConvolution_add_left (continuous_relativeKernelConvolution hM hH)
      (continuous_relativeKernelConvolution hW hH) (hM.add hW)
    rw [hMW,hL,hL']
    rw [relativeKernelConvolution_add_right (continuous_relativeKernelConvolution hM hH) hM hW,
      relativeKernelConvolution_add_right (continuous_relativeKernelConvolution hW hH) hM hW]
    funext z
    dsimp only [T₀,T₁,T]
    ring
  have hMnorm : U M ≤ E^2*‖c‖ := by
    have h := (hMoment (n := 1) (L := 1) hr ht ht le_rfl le_rfl).2
    have hWgt : (∫ z : Z,uvScaledExteriorWeight r 8 z*compactDiagonalProfile4 1 t z) ≤ E^2 := by
      simpa only [uvWeightedL1,compactMixedDiagonalProfile4_same,Complex.norm_real,
        Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _),Nat.reduceAdd] using h
    have hEq : (fun z : Z ↦ uvScaledExteriorWeight r 8 z*‖c*P z‖) =
        fun z ↦ ‖c‖*(uvScaledExteriorWeight r 8 z*compactDiagonalProfile4 1 t z) := by
      funext z
      change uvScaledExteriorWeight r 8 z*‖c*(compactDiagonalProfile4 1 t z : ℂ)‖ = _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)]
      ring
    change (∫ z,uvScaledExteriorWeight r 8 z*‖c*P z‖) ≤ _
    rw [hEq]
    rw [integral_const_mul,mul_comm (E^2)]
    exact mul_le_mul_of_nonneg_left hWgt (norm_nonneg _)
  have hPair {f g : Z → ℂ} (hf : Continuous f) (hg : Continuous g) :
      U (T f g) ≤ U f*(K*r^2)*U g := by
    refine (relativeKernelConvolution_weightedL1_le hr 8 (continuous_relativeKernelConvolution hf hH) hg).trans ?_
    exact mul_le_mul_of_nonneg_right ((relativeKernelConvolution_weightedL1_le hr 8 hf hH).trans
      (mul_le_mul_of_nonneg_left hHnorm (hU₀ f))) (hU₀ g)
  have hT₀L1 : U T₀ ≤ (E^2*‖c‖)^2*(K*r^2)+2*(E^2*‖c‖)*U W*(K*r^2) := by
    have hMM := (hPair hM hM).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hMnorm (mul_nonneg hK (sq_nonneg _))) hMnorm (hU₀ M)
      (by positivity))
    have hMW' := (hPair hM hW).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMnorm (mul_nonneg hK (sq_nonneg _))) (hU₀ W))
    have hWM := (hPair hW hM).trans (mul_le_mul_of_nonneg_left hMnorm
      (mul_nonneg (hU₀ W) (mul_nonneg hK (sq_nonneg _))))
    have hTri := uvWeightedL1_add_le_continuous hr 8 ((hTc hM hM).add (hTc hM hW)) (hTc hW hM)
    have hTri' := uvWeightedL1_add_le_continuous hr 8 (hTc hM hM) (hTc hM hW)
    exact (hTri.trans (add_le_add (hTri'.trans (add_le_add hMM hMW')) hWM)).trans_eq (by ring)
  have hT₀Norm : ordinaryCumulantNorm 1 r T₀ ≤ K*((E^2)^2*a^2+2*E^2*a*Y) := by
    rw [ordinaryMeanNorm_eq]
    refine (mul_le_mul_of_nonneg_left hT₀L1 (sq_nonneg r)).trans_eq ?_
    change _ = K*((E^2)^2*(r^2*‖c‖)^2+2*E^2*(r^2*‖c‖)*(ordinaryCumulantNorm 1 r W))
    rw [ordinaryMeanNorm_eq]
    ring
  obtain ⟨C₀,hC₀⟩ := (isCompact_range hT₀.norm).bddAbove
  have hR₀ := hRem hr hrR p T₀ F₀ hT₀.measurable (fun z ↦ hC₀ (mem_range_self z)) hT₀Even rfl
  have hRatio : (r/R)^2*(R/r)^p = 1 := by rw [hp,zpow_ofNat]; field_simp [hr.ne',hR.ne']
  rw [mul_assoc B, hRatio, mul_one] at hR₀
  have hP₀ := hProj hr p T₀ (hT₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hR₀' : ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2) F₀) ≤
      B*D*(K*((E^2)^2*a^2+2*E^2*a*Y)) :=
    hR₀.trans ((mul_le_mul_of_nonneg_left hP₀ hB).trans
      ((by rw [mul_assoc] : B*(D*ordinaryCumulantNorm 1 r T₀) =
        B*D*ordinaryCumulantNorm 1 r T₀).le.trans
        (mul_le_mul_of_nonneg_left hT₀Norm (mul_nonneg hB hD))))
  have hR₁ := (hProj hR p F₁ ((hSmooth hT₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans
    (mul_le_mul_of_nonneg_left (hSqrt hr hrR hK W H hW hH hWE hWMass hHnorm) hD)
  have hSmoothSplit : compactRelativeSmoothing4 1 d (T F F) = fun z ↦ F₀ z+F₁ z := by
    rw [hSplit]
    exact relativeKernelConvolution_add_right (Complex.continuous_ofReal.comp
      (wilsonCompactDiagonalProfile4_continuous hd)) hT₀ hT₁
  have hProjectSplit := wilsonRelativeZeroMass_add (α*R^2)
    ((hSmooth hT₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hSmooth hT₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hSmoothSplit]
  change ordinaryCumulantNorm 1 R (wilsonRelativeZeroMass (α*R^2) (fun z ↦ F₀ z+F₁ z)) ≤ _
  rw [hProjectSplit]
  have hR₀c := wilsonRelativeZeroMass_continuous (mul_pos hα (sq_pos_of_pos hR)) (hSmooth hT₀)
  have hR₁c := wilsonRelativeZeroMass_continuous (mul_pos hα (sq_pos_of_pos hR)) (hSmooth hT₁)
  have hTri : ordinaryCumulantNorm 1 R (fun z ↦ wilsonRelativeZeroMass (α*R^2) F₀ z +
      wilsonRelativeZeroMass (α*R^2) F₁ z) ≤
      ordinaryCumulantNorm 1 R (wilsonRelativeZeroMass (α*R^2) F₀) +
        ordinaryCumulantNorm 1 R (wilsonRelativeZeroMass (α*R^2) F₁) := by
    simp only [ordinaryMeanNorm_eq,← mul_add]
    exact mul_le_mul_of_nonneg_left (uvWeightedL1_add_le_continuous hR 8 hR₀c hR₁c) (sq_nonneg R)
  have hC₀' : 0 ≤ B*D*(E^2)^2 := by positivity
  have hC₁' : 0 ≤ B*D*(2*E^2) := by positivity
  have hC₂' : 0 ≤ D*A := mul_nonneg hD hA
  have h₀ : B*D*(E^2)^2 ≤ C := (le_add_of_nonneg_right hC₁').trans (le_add_of_nonneg_right hC₂')
  have h₁ : B*D*(2*E^2) ≤ C := (le_add_of_nonneg_left hC₀').trans (le_add_of_nonneg_right hC₂')
  have h₂ : D*A ≤ C := le_add_of_nonneg_left (add_nonneg hC₀' hC₁')
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hY : 0 ≤ Y := by rw [show Y = ordinaryCumulantNorm 1 r W from rfl,ordinaryMeanNorm_eq]; exact mul_nonneg (sq_nonneg _) (hU₀ W)
  refine hTri.trans ((add_le_add hR₀' hR₁).trans ?_)
  calc
    _ = (B*D*(E^2)^2)*(K*a^2)+(B*D*(2*E^2))*(K*(a*Y))+(D*A)*(K*((r/R)^2*Y^2)) := by ring
    _ ≤ C*(K*a^2)+C*(K*(a*Y))+C*(K*((r/R)^2*Y^2)) := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right h₀ (by positivity)) (mul_le_mul_of_nonneg_right h₁ (by positivity)))
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = _ := by ring

end FixedMass
