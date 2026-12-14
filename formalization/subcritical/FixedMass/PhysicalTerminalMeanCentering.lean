import FixedMass.PhysicalTerminalMeanFourier
import FixedMass.PhysicalEffectiveKernelReal

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMeanCentering_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem unitTorusModeFn_zeroMode (x : UnitTorus) :
    torusOperatorModeFn 1 (0 : Grid 4) x = 1 := by
  simp [torusOperatorModeFn]

private theorem unitTorusHeatSymbol_zeroMode (t : ℝ) :
    torusHeatSymbol 1 t (0 : Grid 4) = 1 := by
  simp [torusHeatSymbol, squareSum, periodicFrequency, gridPoint]

set_option maxHeartbeats 1300000 in
theorem integral_mean_kernelCoeff_heat_eq_relative {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun p ↦ V p f)) {M : ℝ}
    (hVb : ∀ᵐ p ∂P, ‖V p‖ ≤ M)
    (hSta : ∀ a x y, (∫ p, physicalHeatSmoothedKernel ht (V p) (a+x,a+y) ∂P) =
      ∫ p, physicalHeatSmoothedKernel ht (V p) (x,y) ∂P) (k : Grid 4) :
    (conj (torusHeatSymbol 1 t k) * torusHeatSymbol 1 t k) *
      (∫ p, torusOperatorKernelCoeff (V p) k k ∂P) =
      ∫ x, torusOperatorModeFn 1 k x * ∫ p, physicalHeatSmoothedKernel ht (V p) (0,x) ∂P := by
  let ν : Measure UnitTorus := volume
  let η := ν.prod ν
  let H (z : (UnitTorus × UnitTorus) × Ω) := physicalHeatSmoothedKernel ht (V z.2) z.1
  let F (z : UnitTorus × UnitTorus) := ∫ p, H (z,p) ∂P
  let ψ := unitTorusModePairWeight k k
  let G (z : (UnitTorus × UnitTorus) × Ω) := ψ z.1 * H z
  have hHM := measurable_physicalHeatKernelField ht V hV
  have hF : Measurable F := hHM.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C,hC,hSize⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hH : Integrable H (η.prod P) := (integrable_const (C*M)).mono' hHM.aestronglyMeasurable (by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hVb] with z hz
    exact (hSize (V z.2) z.1).trans (mul_le_mul_of_nonneg_left hz hC))
  have hG : Integrable G (η.prod P) := hH.mono
    (((continuous_unitTorusModePairWeight k k).measurable.comp measurable_fst).mul hHM).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      simp only [G,ψ,norm_mul,norm_unitTorusModePairWeight,one_mul,le_rfl])
  have hEq (p : Ω) : (∫ z, G (z,p) ∂η) =
      (conj (torusHeatSymbol 1 t k) * torusHeatSymbol 1 t k) * torusOperatorKernelCoeff (V p) k k :=
    integral_physicalHeatSmoothedKernel_modePairing ht (V p) k k
  calc
    _ = ∫ p, ∫ z, G (z,p) ∂η ∂P := by
      simp_rw [hEq,integral_const_mul]
    _ = ∫ z, ∫ p, G (z,p) ∂P ∂η := (integral_integral_swap hG).symm
    _ = ∫ z, ψ z * F z ∂η := by
      simp_rw [G,F,integral_const_mul]
    _ = _ := integral_stationary_mean_mode_eq_relative F hF hH.integral_prod_left hSta k

set_option maxHeartbeats 1300000 in
theorem abs_mean_kernelCoeff_re_le_of_zeroMode {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun p ↦ V p f)) {M : ℝ}
    (hVb : ∀ᵐ p ∂P, ‖V p‖ ≤ M)
    (hSta : ∀ a x y, (∫ p, physicalHeatSmoothedKernel ht (V p) (a+x,a+y) ∂P) =
      ∫ p, physicalHeatSmoothedKernel ht (V p) (x,y) ∂P)
    (hReal : ∀ᵐ p ∂P, ∀ f, unitTorusL2Conjugation (V p f) = V p (unitTorusL2Conjugation f))
    (hZero : (∫ p, torusOperatorKernelCoeff (V p) 0 0 ∂P).re = 0) (k : Grid 4) :
    let F (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel ht (V p) (0,x) ∂P).re
    Integrable (fun x ↦ |F x| * ‖x‖^2) →
    |(∫ p, torusOperatorKernelCoeff (V p) k k ∂P).re| ≤
      Real.exp (2*t*squareSum (periodicFrequency 1 k)) *
        ((torusOperatorModeLipschitzConstant k : ℝ)^2/2) * ∫ x, |F x| * ‖x‖^2 := by
  intro F hMoment
  let ν : Measure UnitTorus := volume
  let ψ (z : UnitTorus × Ω) : (UnitTorus × UnitTorus) × Ω := ((0,z.1),z.2)
  let H₀ (z : (UnitTorus × UnitTorus) × Ω) := physicalHeatSmoothedKernel ht (V z.2) z.1
  let H := H₀ ∘ ψ
  let G (x : UnitTorus) := ∫ p, H (x,p) ∂P
  have hψ : Measurable ψ :=
    ((measurable_const (a := (0 : UnitTorus))).prodMk measurable_fst).prodMk measurable_snd
  have hH₀ : Measurable H₀ := measurable_physicalHeatKernelField ht V hV
  have hH : Measurable H := hH₀.comp hψ
  have hG : Measurable G := hH.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C,hC,hSize⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hI : Integrable G := by
    have hHI : Integrable H (ν.prod P) := (integrable_const (C*M)).mono' hH.aestronglyMeasurable (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hVb] with z hz
      exact (hSize (V z.2) (0,z.1)).trans (mul_le_mul_of_nonneg_left hz hC))
    exact hHI.integral_prod_left
  have hFG (x : UnitTorus) : G x = (F x : ℂ) := by
    have hHReal : (fun p ↦ H (x,p)) =ᵐ[P] fun p ↦ ((H (x,p)).re : ℂ) :=
      hReal.mono fun p hp ↦ (physicalHeatSmoothedKernel_real_of_conjugation ht (V p) hp 0 x).symm
    have h := integral_congr_ae hHReal
    rw [integral_complex_ofReal] at h
    change G x = ((∫ p, (H (x,p)).re ∂P : ℝ) : ℂ) at h
    change G x = ((G x).re : ℂ)
    have hRe := congrArg Complex.re h
    rw [Complex.ofReal_re] at hRe
    rw [hRe]
    exact h
  have hF : Measurable F := Complex.continuous_re.measurable.comp hG
  have hFI : Integrable F := hI.re
  have hZero' : (∫ x, F x) = 0 := by
    have hZ := integral_mean_kernelCoeff_heat_eq_relative ht V hV hVb hSta 0
    simp only [unitTorusHeatSymbol_zeroMode, map_one, one_mul, unitTorusModeFn_zeroMode] at hZ
    have hGI : (∫ x, G x) = ((∫ x, F x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ hFG)
    change (∫ p, torusOperatorKernelCoeff (V p) 0 0 ∂P) = ∫ x, G x at hZ
    rw [hGI] at hZ
    have h := congrArg Complex.re hZ
    rw [Complex.ofReal_re,hZero] at h
    exact h.symm
  have hW : Integrable (fun x ↦ torusOperatorModeFn 1 k x * G x) :=
    hI.mono ((continuous_unitTorusOperatorModeFn k).measurable.mul hG).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp only [norm_mul,norm_unitTorusOperatorModeFn,one_mul,le_rfl])
  have hK := congrArg Complex.re (integral_mean_kernelCoeff_heat_eq_relative ht V hV hVb hSta k)
  let a := t*squareSum (periodicFrequency 1 k)
  have hs : conj (torusHeatSymbol 1 t k) * torusHeatSymbol 1 t k =
      ((Real.exp (-2*a) : ℝ) : ℂ) := by
    change conj (Complex.exp (-(a : ℂ))) * Complex.exp (-(a : ℂ)) = _
    rw [← Complex.ofReal_neg,← Complex.ofReal_exp,Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  change ((conj (torusHeatSymbol 1 t k) * torusHeatSymbol 1 t k) *
    (∫ p, torusOperatorKernelCoeff (V p) k k ∂P)).re = (∫ x, torusOperatorModeFn 1 k x * G x).re at hK
  have hRight : (∫ x, torusOperatorModeFn 1 k x * G x).re =
      ∫ x, (torusOperatorModeFn 1 k x).re * F x := by
    refine (integral_re hW).symm.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by simp [hFG,Complex.mul_re]
  rw [hRight,hs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hK
  have h := abs_diagonal_mode_mean_sub_constant_le_relative_secondMoment F hF hFI hMoment k
  rw [hZero',sub_zero, ← hK,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (2*a))
  rw [← mul_assoc,← Real.exp_add,show 2*a + (-2*a) = 0 by ring,Real.exp_zero,one_mul] at h'
  dsimp only [a] at h'
  exact h'.trans_eq (by ring)

end FixedMass
