import FixedMass.PhysicalRareTensorMean
import FixedMass.PhysicalCoarsePolynomialWeight

/-! Read the mean of a compact product test from the ordinary
relative first cumulant. The loss is the actual squared ratio of the
observation radius to the tested radius. -/

open Function MeasureTheory Metric PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance physicalRareTensorMeanBandUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_abs_physicalRareTensor_mean_le_of_ordinary_band :
    ∃ C ≥ 0, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {t b r M A B : ℝ} [Fact (0 < (1:ℝ)/r)]
      (ht : 0 < t) (hb : 0 < b) (hr : 0 < r) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
      (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
      (hBound : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ M)
      (f k : C(UnitTorus, ℝ)) (hf : ∀ x, ‖f x‖ ≤ (A/r)*coarsePolynomialWeight r x)
      (hk : ∀ x, ‖k x‖ ≤ (B/r)*coarsePolynomialWeight r x),
      let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂μ
      (∀ x y, F (x,y) = F (0,y-x)) →
      let ψ := physicalCoarseTensorTest (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
      |∫ ω,physicalFullKernelCellPairing ht V ψ univ ω ∂μ| ≤ C*A*B*(r/b)^2*
        ordinaryCumulantNorm 1 b (physicalRelativeCumulant μ ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder) := by
  obtain ⟨C,hC,hWeight⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ t b r M A B _ ht hb hr hM hA hB V hV hBound f k hf hk F hSta ψ
  let ν : Measure UnitTorus := volume
  let G (z : UnitTorus × UnitTorus) := ∫ ω,(physicalHeatSmoothedKernel ht (V ω) z).re ∂μ
  let J := ordinaryCumulantNorm 1 b
    (physicalRelativeCumulant μ ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder)
  obtain ⟨E,hE,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hKernel := measurable_physicalHeatKernelField ht V hV
  have hIF (z : UnitTorus × UnitTorus) : Integrable (fun ω ↦ physicalHeatSmoothedKernel ht (V ω) z) μ :=
    (integrable_const (E*M)).mono'
      (hKernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hBound.mono fun ω hω ↦ (hKer (V ω) z).trans (mul_le_mul_of_nonneg_left hω hE))
  have hRe (z : UnitTorus × UnitTorus) : G z = (F z).re := integral_re (𝕜 := ℂ) (hIF z)
  have hSup (y : UnitTorus) : ‖k y‖ ≤ B/r :=
    (hk y).trans (mul_le_of_le_one_right (div_nonneg hB hr.le) (coarsePolynomialWeight_le_one _))
  have hRaw := abs_integral_physicalRareTensor_mean_le μ ht hM (div_nonneg hB hr.le) V hV hBound f k hSup
    (fun x y ↦ by change G (x,y) = G (0,y-x); rw [hRe,hRe,hSta])
  let w (y : UnitTorus) := uvScaledRelativeWeight b 8 y
  have hwC : Continuous w := by unfold w uvScaledRelativeWeight; fun_prop
  have hwI := hwC.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hw (y : UnitTorus) : 1 ≤ w y := by
    unfold w uvScaledRelativeWeight
    exact one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg hb.le))
  have hFC : Measurable F := hKernel.stronglyMeasurable.integral_prod_right'.measurable
  have hF0 (y : UnitTorus) : ‖F (0,y)‖ ≤ E*M := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (hBound.mono fun ω hω ↦
      (hKer (V ω) (0,y)).trans (mul_le_mul_of_nonneg_left hω hE))
    simpa only [measureReal_univ_eq_one,mul_one] using h
  have hFI : Integrable (fun y ↦ w y*‖F (0,y)‖) ν := by
    refine (hwI.const_mul (E*M)).mono'
      (hwC.measurable.mul (hFC.comp (measurable_const.prodMk measurable_id)).norm).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [norm_mul,Real.norm_of_nonneg (zero_le_one.trans (hw y)),norm_norm,mul_comm (E*M)]
    exact mul_le_mul_of_nonneg_left (hF0 y) (zero_le_one.trans (hw y))
  have hJ' : J = b^2 * ∫ y,w y*‖F (0,y)‖ := by
    dsimp only [J,w,F]
    exact ordinaryCumulantNorm_mean_eq_relative_weighted_integral μ ht V b
  have hRel : (∫ y,‖G (0,y)‖) ≤ J/b^2 := by
    rw [hJ']
    rw [mul_comm (b^2),mul_div_cancel_right₀ _ (sq_pos_of_pos hb).ne']
    apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hFI
    exact .of_forall fun y ↦ by
      change ‖G (0,y)‖ ≤ w y*‖F (0,y)‖
      rw [hRe,Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _) (hw y))
  have hFint := f.continuous.norm.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hWI := (continuous_coarsePolynomialWeight (L := 1) r).integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have hL1 : (∫ y,‖f y‖) ≤ (A/r)*(C*r^4) := by
    refine (integral_mono hFint (hWI.const_mul (A/r)) hf).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hWeight hr) (div_nonneg hA hr.le)
  have hJ : 0 ≤ J/b^2 := (integral_nonneg (fun _ ↦ norm_nonneg _)).trans hRel
  refine hRaw.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hL1 (div_nonneg hB hr.le)) hRel
    (integral_nonneg (fun _ ↦ norm_nonneg _)) (by positivity)).trans_eq ?_
  field_simp [hr.ne',hb.ne']
  <;> ring

end FixedMass
