import FixedMass.RareCenteredChart
import PAM4D.TorusHeatMultiplier

/-! Identification of zero-extended real torus heat with the periodized Gaussian. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 850000

variable {L : ℝ} [Fact (0 < L)]

def rareTorusRealHeat (t : ℝ) (ht : 0 ≤ t) : TorusRealL2 L →L[ℝ] TorusRealL2 L :=
  let μ : Measure (PAMTorus L) := volume
  Complex.reCLM.compLpL 2 μ ∘L (torusFourierHeat (L := L) t ht).restrictScalars ℝ ∘L
    Complex.ofRealCLM.compLpL 2 μ

theorem rareTorusRealHeat_norm_le (t : ℝ) (ht : 0 ≤ t) :
    ‖rareTorusRealHeat (L := L) t ht‖ ≤ 1 := by
  let μ : Measure (PAMTorus L) := volume
  let R := Complex.reCLM.compLpL 2 μ
  let J := Complex.ofRealCLM.compLpL 2 μ
  let H := (torusFourierHeat (L := L) t ht).restrictScalars ℝ
  have hr : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
      simpa only [one_mul,Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hj : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one fun z => by
      simp only [one_mul, Complex.ofRealCLM_apply, Complex.norm_real, le_refl]
  have hR : ‖R‖ ≤ 1 := (Complex.reCLM.norm_compLpL_le (p := 2) (μ := μ)).trans hr
  have hJ : ‖J‖ ≤ 1 := (Complex.ofRealCLM.norm_compLpL_le (p := 2) (μ := μ)).trans hj
  have hH : ‖H‖ ≤ 1 := by
    rw [show ‖H‖ = ‖torusFourierHeat (L := L) t ht‖ from ContinuousLinearMap.norm_restrictScalars _]
    exact torusFourierHeat_norm_le t ht
  change ‖R ∘L H ∘L J‖ ≤ 1
  calc
    _ ≤ ‖R‖ * ‖H ∘L J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 * 1) := mul_le_mul hR
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hH hJ (norm_nonneg _) zero_le_one))
      (norm_nonneg _) zero_le_one
    _ = _ := by norm_num

theorem rareTorusRealHeat_coe {t : ℝ} (ht : 0 < t) (f : TorusRealL2 L) :
    ⇑(rareTorusRealHeat t ht.le f) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => ∫ y, compactTorusHeat4 L t (x - y) * f y := by
  let μ : Measure (PAMTorus L) := volume
  let J := Complex.ofRealCLM.compLpL 2 μ
  let R := Complex.reCLM.compLpL 2 μ
  let g := torusFourierHeat t ht.le (J f)
  have hJ : ⇑(J f) =ᵐ[μ] fun x => (f x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL f
  have hR : ⇑(R g) =ᵐ[μ] fun x => (g x).re :=
    Complex.reCLM.coeFn_compLpL g
  have hG : ⇑g =ᵐ[μ] boundedIntegralKernelFn μ (torusHeatKernel L t) (J f) := by
    dsimp only [g]
    rw [← torusHeatIntegralOperator_eq_fourier t ht]
    exact torusHeatIntegralOperator_coe t ht (J f)
  change ⇑(R g) =ᵐ[μ] _
  filter_upwards [hR,hG] with x hx₁ hx₂
  rw [hx₁,hx₂]
  change (∫ y : PAMTorus L, (compactTorusHeat4 L t (x - y) : ℂ) * J f y).re = _
  have hEq : (fun y : PAMTorus L => (compactTorusHeat4 L t (x - y) : ℂ) * J f y) =ᵐ[μ]
      fun y => (compactTorusHeat4 L t (x - y) : ℂ) * (f y : ℂ) := by
    filter_upwards [hJ] with y hy
    rw [hy]
  rw [integral_congr_ae hEq]
  have hMeas : StronglyMeasurable (fun y : PAMTorus L => (compactTorusHeat4 L t (x - y) : ℂ) * (f y : ℂ)) :=
    ((Complex.continuous_ofReal.measurable.comp
      ((compactTorusHeat4_measurable L t).comp (measurable_const.sub measurable_id))).mul
      (Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable f).measurable)).stronglyMeasurable
  obtain ⟨B,hB,hKernel⟩ := torusHeatKernel_bounded (L := L) ht
  have hInt : Integrable (fun y : PAMTorus L =>
      (compactTorusHeat4 L t (x - y) : ℂ) * (f y : ℂ)) μ := by
    have hF : Integrable (fun y : PAMTorus L => ‖f y‖) μ :=
      ((Lp.memLp f).norm).integrable (by norm_num)
    refine (hF.const_mul B).mono' hMeas.aestronglyMeasurable (.of_forall fun y => ?_)
    change ‖(compactTorusHeat4 L t (x - y) : ℂ) * (f y : ℂ)‖ ≤ B * ‖f y‖
    rw [norm_mul, Complex.norm_real (f y)]
    exact mul_le_mul_of_nonneg_right (hKernel (x,y)) (norm_nonneg (f y))
  calc
    _ = ∫ y : PAMTorus L, ((compactTorusHeat4 L t (x - y) : ℂ) * (f y : ℂ)).re ∂μ :=
      (integral_re hInt).symm
    _ = _ := by simp only [← Complex.ofReal_mul, Complex.ofReal_re, μ]

theorem rareCenteredRealHeat_coe {t : ℝ} (ht : 0 < t) (f : EuclideanRealL2) :
    ⇑(centeredTorusOperator (rareTorusRealHeat (L := L) t ht.le) f) =ᵐ[volume]
      (centeredFundamentalCell4 L).indicator
        (fun x => ∫ y in centeredFundamentalCell4 L, periodHeat4Real L t (x - y) * f y) := by
  let C := centeredFundamentalCell4 L
  let I := centeredTorusL2Embedding L
  let g := rareCenteredTorusRestriction L f
  let a := rareTorusRealHeat t ht.le g
  let q (x : Coordinates 4) := ∫ y in C, periodHeat4Real L t (x - y) * f y
  have hP := torusProjection4_centered_measurePreserving L
  have hC : MeasurableSet C := centeredFundamentalCell4_measurable L
  change ⇑(I (rareTorusRealHeat t ht.le (I.toContinuousLinearMap.adjoint f))) =ᵐ[volume] C.indicator q
  rw [← rareCenteredTorusRestriction_eq_adjoint L f]
  exact (centeredTorusL2Embedding_coe L a).trans ((ae_eq_restrict_iff_indicator_ae_eq hC).mp (by
    filter_upwards [hP.quasiMeasurePreserving.ae (rareTorusRealHeat_coe ht g)] with x hx
    change a (torusProjection4 L x) = q x
    rw [hx]
    let b (y : PAMTorus L) := compactTorusHeat4 L t (torusProjection4 L x - y) * g y
    have hb : Measurable b := ((compactTorusHeat4_measurable L t).comp
      (measurable_const.sub measurable_id)).mul (Lp.stronglyMeasurable g).measurable
    have hMap := integral_map hP.measurable.aemeasurable
      (hb.aestronglyMeasurable (μ := Measure.map (torusProjection4 L) (volume.restrict C)))
    change (∫ y : PAMTorus L, b y) = q x
    rw [hP.map_eq] at hMap
    rw [hMap]
    apply integral_congr_ae
    filter_upwards [hP.quasiMeasurePreserving.ae (rareCenteredTorusRestriction_coe L f),
      ae_restrict_mem hC] with y hy hcy
    change compactTorusHeat4 L t (torusProjection4 L x - torusProjection4 L y) * g (torusProjection4 L y) =
      periodHeat4Real L t (x - y) * f y
    rw [← torusProjection4_sub,compactTorusHeat4_projection,
      show g (torusProjection4 L y) = f y from hy.trans (congrArg f (rareCenteredRepresentative_projection L hcy))]))

end FixedMass
