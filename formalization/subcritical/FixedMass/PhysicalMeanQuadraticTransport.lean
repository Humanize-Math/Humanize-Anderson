import FixedMass.RelativeKernelConvolutionAlgebra

/-! Two even, zero-mass mean factors gain the additional quadratic
radius ratio in the projected order-one equation. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_meanQuadratic_convolution_transport_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R K : ℝ}, 0 < r → r < R → 0 ≤ K →
      ∀ (F H : (Fin 1 → UnitTorus) → ℂ), Continuous F → Continuous H →
      (∀ z, F (-z) = F z) → (∫ z,F z) = 0 →
      uvWeightedL1 volume (uvScaledExteriorWeight r 8) H ≤ K*r^2 →
      ordinaryCumulantNorm 1 R (compactRelativeSmoothing4 1 (α*(R^2-r^2))
        (relativeKernelConvolution (relativeKernelConvolution F H) F)) ≤
        C*K*(r/R)^2*(ordinaryCumulantNorm 1 r F)^2 := by
  obtain ⟨A,hA,hHeat⟩ := scaledCumulantNorm_even_heatTransport (L := 1) (n := 1) hα
  refine ⟨4*A^2,by positivity,?_⟩
  intro r R K hr hrR hK F H hF hH hEven hMass hHbound
  let Z := Fin 1 → UnitTorus
  let S := Real.sqrt ((R^2+r^2)/2)
  let t := α*(S^2-r^2)
  have hR : 0 < R := hr.trans hrR
  have hSq : r^2 < R^2 := pow_lt_pow_left₀ hrR hr.le (by norm_num)
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hS : S^2 = (R^2+r^2)/2 := Real.sq_sqrt (by positivity)
  have hrS : r < S := (sq_lt_sq₀ hr.le hS₀).mp (by rw [hS]; linarith)
  have hSR : S < R := (sq_lt_sq₀ hS₀ hR.le).mp (by rw [hS]; linarith)
  have ht : 0 < t := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrS hr.le (by norm_num)))
  have htime : α*(R^2-r^2) = t+t := by
    dsimp only [t]
    rw [hS]
    ring
  let F' := compactRelativeSmoothing4 1 t F
  have hF' : Continuous F' :=
    continuous_relativeKernelConvolution (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous ht)) hF
  let U (a : ℝ) (J : Z → ℂ) := uvWeightedL1 volume (uvScaledExteriorWeight a 8) J
  have hNon (a : ℝ) (ha : 0 < a) (J : Z → ℂ) : 0 ≤ U a J :=
    integral_nonneg fun z ↦ mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le ha 8 z)) (norm_nonneg _)
  have hMon {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {J : Z → ℂ} (hJ : Continuous J) :
      U b J ≤ U a J := by
    have hI (ρ : ℝ) : Integrable (fun z : Z ↦ uvScaledExteriorWeight ρ 8 z*‖J z‖) :=
      ((uvScaledExteriorWeight_continuous ρ 8 1).mul hJ.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact integral_mono (hI b) (hI a) (fun z ↦
      mul_le_mul_of_nonneg_right (uvScaledExteriorWeight_scale_le ha hab 8 z) (norm_nonneg _))
  have hI : Integrable F := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFdecay : U S F' ≤ A*(r/S)^2*U r F := by
    have h := hHeat hr hrS 0 F hI hF.measurable hEven hMass
    simpa only [scaledCumulantNorm,zpow_zero,one_mul,mul_one,U,uvWeightedL1] using h
  have hFout : U R F' ≤ A*(r/S)^2*U r F := (hMon (hr.trans hrS) hSR.le hF').trans hFdecay
  have hHout : U R H ≤ K*r^2 := (hMon hr hrR.le hH).trans hHbound
  have hConv := relativeKernelConvolution_weightedL1_le hR 8
    (continuous_relativeKernelConvolution hF' hH) hF'
  have hConv' := relativeKernelConvolution_weightedL1_le hR 8 hF' hH
  have hProd : U R (relativeKernelConvolution (relativeKernelConvolution F' H) F') ≤
      (A*(r/S)^2*U r F)*(K*r^2)*(A*(r/S)^2*U r F) := by
    have hAF : 0 ≤ A*(r/S)^2*U r F := mul_nonneg (mul_nonneg hA (sq_nonneg _)) (hNon r hr F)
    refine hConv.trans (mul_le_mul ?_ hFout (hNon R hR F') (mul_nonneg hAF (mul_nonneg hK (sq_nonneg r))))
    exact hConv'.trans (mul_le_mul hFout hHout (hNon R hR H)
      (mul_nonneg (mul_nonneg hA (sq_nonneg _)) (hNon r hr F)))
  have hScale : (R^2/S^2)^2 ≤ 4 := by
    have hSpos : 0 < S := hr.trans hrS
    have h₂ : R^2/S^2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hSpos)).mpr (by rw [hS]; linarith [sq_nonneg r])
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by positivity) h₂ 2
  rw [htime,compactRelativeSmoothing4_convolution_split ht hF hF hH]
  have hNr : ordinaryCumulantNorm 1 r F = r^2*U r F := by
    unfold ordinaryCumulantNorm scaledCumulantNorm
    norm_num
    rfl
  change R^(4-2*(1:ℤ))*U R (relativeKernelConvolution (relativeKernelConvolution F' H) F') ≤ _
  norm_num only [show (4-2*(1:ℤ)) = 2 by decide,zpow_ofNat]
  refine (mul_le_mul_of_nonneg_left hProd (sq_nonneg R)).trans ?_
  rw [hNr]
  have he : R^2*(A*(r/S)^2*U r F*(K*r^2)*(A*(r/S)^2*U r F)) =
      (R^2/S^2)^2 * (A^2*K*(r/R)^2*(r^2*U r F)^2) := by
    field_simp [hR.ne',(hr.trans hrS).ne']
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right hScale (by positivity)).trans_eq (by ring)

end FixedMass
