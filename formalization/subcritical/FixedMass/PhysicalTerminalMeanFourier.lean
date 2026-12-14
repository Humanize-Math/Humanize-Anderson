import FixedMass.PhysicalModeLipschitz

/-! The even real mean requires a second, rather than a first, relative
moment in the fixed-mode centering estimate. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMeanFourier_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitTorusModeFn_zero (k : Grid 4) :
    torusOperatorModeFn 1 k (0 : UnitTorus) = 1 := by
  simp [torusOperatorModeFn, fourier_eval_zero]

theorem abs_torusOperatorModeFn_re_sub_one_le_sq (k : Grid 4) (x : UnitTorus) :
    |(torusOperatorModeFn 1 k x).re - 1| ≤
      (torusOperatorModeLipschitzConstant k : ℝ)^2 * ‖x‖^2 / 2 := by
  let z := torusOperatorModeFn 1 k x
  have hZ : ‖z‖ = 1 := norm_unitTorusOperatorModeFn k x
  have hz : z.re ≤ 1 := (Complex.re_le_norm _).trans_eq hZ
  change |z.re - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos_of_le hz)]
  have hsq : ‖z-1‖^2 = 2*(1-z.re) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    have h := Complex.sq_norm z
    rw [hZ,Complex.normSq_apply] at h
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    nlinarith only [h]
  have h := (lipschitzWith_torusOperatorModeFn k).dist_le_mul x 0
  rw [dist_zero_right,dist_eq_norm,unitTorusModeFn_zero] at h
  change ‖z-1‖ ≤ _ at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hsq,mul_pow] at h'
  linarith only [h']

theorem abs_diagonal_mode_mean_sub_constant_le_relative_secondMoment
    (F : UnitTorus → ℝ) (hF : Measurable F) (hFI : Integrable F)
    (hMoment : Integrable (fun x ↦ |F x| * ‖x‖^2)) (k : Grid 4) :
    |(∫ x, (torusOperatorModeFn 1 k x).re * F x) - ∫ x, F x| ≤
      ((torusOperatorModeLipschitzConstant k : ℝ)^2/2) * ∫ x, |F x| * ‖x‖^2 := by
  let A (x : UnitTorus) := (torusOperatorModeFn 1 k x).re * F x
  let D := (torusOperatorModeLipschitzConstant k : ℝ)^2/2
  have hA : Integrable A := hFI.mono
    ((Complex.continuous_re.measurable.comp (continuous_unitTorusOperatorModeFn k).measurable).mul hF).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [show A x = (torusOperatorModeFn 1 k x).re * F x from rfl, norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_re_le_norm _).trans_eq (norm_unitTorusOperatorModeFn k x)))
  change |(∫ x, A x)-(∫ x, F x)| ≤ _
  rw [← integral_sub hA hFI,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hA.sub hFI).norm (hMoment.const_mul D) fun x ↦ ?_).trans_eq
    (by rw [integral_const_mul])
  change ‖A x - F x‖ ≤ _
  rw [show A x-F x = ((torusOperatorModeFn 1 k x).re-1)*F x by dsimp only [A]; ring,norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (abs_torusOperatorModeFn_re_sub_one_le_sq k x) (abs_nonneg _)).trans_eq ?_
  dsimp only [D]
  ring

theorem integral_stationary_mean_mode_eq_relative (F : UnitTorus × UnitTorus → ℂ) (hF : Measurable F)
    (hFI : Integrable F ((volume : Measure UnitTorus).prod volume))
    (hSta : ∀ a x y, F (a+x,a+y) = F (x,y)) (k : Grid 4) :
    (∫ z, unitTorusModePairWeight k k z * F z ∂(volume : Measure UnitTorus).prod volume) =
      ∫ x, torusOperatorModeFn 1 k x * F (0,x) := by
  let ν : Measure UnitTorus := volume
  let G (z : UnitTorus × UnitTorus) := unitTorusModePairWeight k k z * F z
  let e := torusOperatorModeFn 1 k
  have hGI : Integrable G (ν.prod ν) := hFI.mono
    ((continuous_unitTorusModePairWeight k k).measurable.mul hF).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        simp only [G,norm_mul,norm_unitTorusModePairWeight,one_mul,le_rfl])
  have hA (x : UnitTorus) : (∫ y, G (x,y) ∂ν) = ∫ z, e z * F (0,z) ∂ν := by
    have h := integral_add_left_eq_self (μ := ν) (fun y ↦ G (x,y)) x
    rw [← h]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      have hF' : F (x,x+z) = F (0,z) := by simpa only [add_zero] using hSta x 0 z
      have hE : conj (e x) * e x = 1 := by
        rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,norm_unitTorusOperatorModeFn]
        norm_num
      change (conj (e x) * e (x+z)) * F (x,x+z) = _
      rw [show e (x+z) = e x*e z from torusOperatorModeFn_unit_add k x z,← mul_assoc,hE,one_mul,hF']
  haveI : IsProbabilityMeasure ν := ⟨by rw [torusVolume4]; norm_num⟩
  change (∫ z, G z ∂ν.prod ν) = _
  rw [integral_prod G hGI]
  simp_rw [hA,integral_const, Measure.real,measure_univ, ENNReal.toReal_one, one_smul]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

end FixedMass
