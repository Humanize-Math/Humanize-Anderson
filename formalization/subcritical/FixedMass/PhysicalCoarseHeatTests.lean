import FixedMass.PhysicalCoarseTestDilation
import FixedMass.PhysicalCoarseTestPairing
import PAM4D.WilsonSplitEndpointDensity

/-! Continuous real heat tests and the exact subtraction of each
endpoint heat time in v9, §5.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {L : ℝ} [Fact (0 < L)]

def coarseRealHeatConvolution (t : ℝ) (ht : 0 < t) (f : C(PAMTorus L, ℝ)) : C(PAMTorus L, ℝ) :=
  let g : C(PAMTorus L, ℂ) := ⟨fun x ↦ (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  (⟨Complex.re,Complex.continuous_re⟩ : C(ℂ,ℝ)).comp
    (uvComplexHeatConvolution L (t : ℂ) (by simpa only [Complex.ofReal_re] using ht) g)

set_option maxHeartbeats 850000 in
theorem coarseRealHeatConvolution_apply {t : ℝ} (ht : 0 < t) (f : C(PAMTorus L, ℝ)) (x : PAMTorus L) :
    coarseRealHeatConvolution t ht f x = ∫ y, compactTorusHeat4 L t (x-y) * f y := by
  let μ : Measure (PAMTorus L) := volume
  let g : C(PAMTorus L, ℂ) := ⟨fun x ↦ (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  let k := compactTorusComplexHeat4 L (t : ℂ)
  have ht' : 0 < ((t : ℂ)).re := by simpa only [Complex.ofReal_re] using ht
  haveI : μ.IsNegInvariant := ⟨by
    rw [show μ = volume from rfl,volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq⟩
  let F (y : PAMTorus L) := k (x-y) * g y
  have hKernel := compactTorusComplexHeat4_integrable L (t : ℂ) ht'
  have hMap : MeasurePreserving (fun y : PAMTorus L ↦ x-y) μ μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ)
  have hK : Integrable (fun y ↦ k (x-y)) μ := (hMap.integrable_comp hKernel.aestronglyMeasurable).2 hKernel
  have hF : Integrable F μ := (hK.norm.const_mul ‖g‖).mono'
    (hK.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable) (.of_forall fun y ↦ by
        rw [show ‖F y‖ = ‖k (x-y)‖ * ‖g y‖ from norm_mul _ _]
        rw [mul_comm ‖g‖]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _))
  change ((uvConvolution μ k (compactTorusComplexHeat4_integrable L (t : ℂ) ht') g) x).re = _
  rw [uvConvolution_kernel_form μ k]
  have hRe := integral_re (𝕜 := ℂ) hF
  change (∫ y, (F y).re ∂μ) = (∫ y, F y ∂μ).re at hRe
  change (∫ y, F y ∂μ).re = _
  rw [← hRe]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [F,k,g,ContinuousMap.coe_mk,compactTorusComplexHeat4_real_time,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

set_option maxHeartbeats 850000 in
theorem unitCoarseTestL2_heatConvolution {t : ℝ} (ht : 0 < t) (f : C(UnitTorus, ℝ)) :
    unitCoarseTestL2 (coarseRealHeatConvolution t ht f) = torusFourierHeat t ht.le (unitCoarseTestL2 f) := by
  rw [← torusHeatIntegralOperator_eq_fourier t ht]
  apply Lp.ext
  filter_upwards [unitCoarseTestL2_ae_coe (coarseRealHeatConvolution t ht f),
    torusHeatIntegralOperator_coe t ht (unitCoarseTestL2 f)] with x hx hK
  rw [hx,hK,coarseRealHeatConvolution_apply,← integral_complex_ofReal]
  exact integral_congr_ae ((unitCoarseTestL2_ae_coe f).mono fun y hy ↦ by
    change ((compactTorusHeat4 1 t (x-y) * f y : ℝ) : ℂ) = torusHeatKernel 1 t (x,y) * (unitCoarseTestL2 f) y
    rw [hy,Complex.ofReal_mul]
    rfl)

set_option maxHeartbeats 850000 in
theorem coarseRealHeatConvolution_unit_dilation {r : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r)
    {t : ℝ} (ht : 0 < t) (f : C(PAMTorus (1/r), ℝ)) :
    coarseRealHeatConvolution (r^2*t) (mul_pos (pow_pos hr 2) ht) (unitCoarseDilatedTest f) =
      unitCoarseDilatedTest (coarseRealHeatConvolution t ht f) := by
  ext x
  let e := torusUVDilation 1 r
  let y := e.symm x
  have hy : e y = x := e.apply_symm_apply x
  change coarseRealHeatConvolution (r^2*t) (mul_pos (pow_pos hr 2) ht) (unitCoarseDilatedTest f) x =
    coarseRealHeatConvolution t ht f y
  rw [← hy]
  rw [coarseRealHeatConvolution_apply,coarseRealHeatConvolution_apply]
  let F (w : UnitTorus) := compactTorusHeat4 1 (r^2*t) (e y-w) * unitCoarseDilatedTest f w
  have hF : Measurable F := ((compactTorusHeat4_measurable 1 (r^2*t)).comp (measurable_const.sub measurable_id)).mul
    (unitCoarseDilatedTest f).continuous.measurable
  have h := torusUVDilation_haarIntegral (L := 1) hr hF.stronglyMeasurable
  change (∫ w, F w) = r^4*∫ z, F (e z) at h
  change (∫ w, F w) = _
  rw [h]
  have hF' (z : PAMTorus (1/r)) : F (e z) = r⁻¹^4*(compactTorusHeat4 (1/r) t (y-z) * f z) := by
    dsimp only [F,unitCoarseDilatedTest,ContinuousMap.coe_mk]
    rw [Homeomorph.symm_apply_apply,← torusUVDilation_sub,torusUVDilation_heat hr]
    ring
  simp_rw [hF']
  rw [integral_const_mul,← mul_assoc]
  field_simp [hr.ne']

set_option maxHeartbeats 850000 in
theorem physicalFullKernelCellPairing_mixedTimeTensor_eq_operator
    {Ω I : Type*} [Fintype I] {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (a : I → ℝ)
    (f k : I → C(UnitTorus, ℝ)) (s u : I → ℝ) (hs : ∀ i, t < s i) (hu : ∀ i, t < u i) (p : Ω) :
    physicalFullKernelCellPairing ht V
      (physicalCoarseTensorTest a (fun i ↦ coarseRealHeatConvolution (s i-t) (sub_pos.mpr (hs i)) (f i))
        (fun i ↦ coarseRealHeatConvolution (u i-t) (sub_pos.mpr (hu i)) (k i))) univ p =
      ∑ i, a i * (⟪torusFourierHeat (s i) (ht.le.trans (hs i).le) (unitCoarseTestL2 (f i)),
        V p (torusFourierHeat (u i) (ht.le.trans (hu i).le) (unitCoarseTestL2 (k i)))⟫_ℂ).re := by
  rw [physicalFullKernelCellPairing_tensorTest_eq_heatPair]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitCoarseTestL2_heatConvolution,unitCoarseTestL2_heatConvolution,
    unitCoarseTestL2_subtract_heat_times ht.le (hs i).le,unitCoarseTestL2_subtract_heat_times ht.le (hu i).le]

end FixedMass
