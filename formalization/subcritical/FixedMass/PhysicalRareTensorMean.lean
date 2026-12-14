import FixedMass.PhysicalHeatKernelCellDecay
import FixedMass.PhysicalCoarseTensorTest
import FixedMass.PhysicalPointMeanResmooth

/-! A stationary mean kernel is controlled in every product test by
its integrated relative profile. This is the deterministic mean
discarded when the centered nonlinear estimate is used. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalRareTensorMeanUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2400000 in
theorem abs_integral_physicalRareTensor_mean_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {t M K : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hK : 0 ≤ K) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hBound : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ M)
    (f k : C(UnitTorus, ℝ)) (hSup : ∀ y, ‖k y‖ ≤ K) :
    let F (z : UnitTorus × UnitTorus) := ∫ ω,(physicalHeatSmoothedKernel ht (V ω) z).re ∂μ
    (∀ x y, F (x,y) = F (0,y-x)) →
    let ψ := physicalCoarseTensorTest (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
    |∫ ω,physicalFullKernelCellPairing ht V ψ univ ω ∂μ| ≤
      K*(∫ x,‖f x‖)*(∫ y,‖F (0,y)‖) := by
  intro F hSta ψ
  let Z := UnitTorus × UnitTorus
  let ν : Measure UnitTorus := volume
  let σ : Measure Z := ν.prod ν
  let G (z : Z × Ω) := (physicalHeatSmoothedKernel ht (V z.2) z.1).re
  let Y (z : Z × Ω) := ψ z.1*G z
  have hG : Measurable G :=
    Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField ht V hV)
  have hY : Measurable Y := (ψ.continuous.measurable.comp measurable_fst).mul hG
  obtain ⟨D,hD,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hYI : Integrable Y (σ.prod μ) := by
    refine (integrable_const (‖ψ‖*(D*M))).mono' hY.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := σ) (ν := μ)).ae hBound] with z hz
    change ‖ψ z.1*G z‖ ≤ _
    rw [norm_mul]
    have hGz : ‖G z‖ ≤ D*M := (Complex.abs_re_le_norm _).trans
      ((hKer (V z.2) z.1).trans (mul_le_mul_of_nonneg_left hz hD))
    exact mul_le_mul (ψ.norm_coe_le_norm _) hGz (norm_nonneg _) (norm_nonneg _)
  have hMean : (∫ ω,physicalFullKernelCellPairing ht V ψ univ ω ∂μ) = ∫ z, ψ z*F z ∂σ := by
    have hSwap : (∫ ω,∫ z,Y (z,ω) ∂σ ∂μ) = ∫ z,∫ ω,Y (z,ω) ∂μ ∂σ :=
      (integral_integral_swap (μ := σ) (ν := μ) (f := fun z ω ↦ Y (z,ω)) hYI).symm
    simp only [physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
    refine hSwap.trans ?_
    exact integral_congr_ae (.of_forall fun z ↦ by
      change (∫ ω, ψ z*(physicalHeatSmoothedKernel ht (V ω) z).re ∂μ) = _
      rw [integral_const_mul])
  have hFI : Integrable (fun z : Z ↦ ψ z*F z) σ := by
    refine hYI.integral_prod_left.congr (.of_forall fun z ↦ ?_)
    change (∫ ω, ψ z*(physicalHeatSmoothedKernel ht (V ω) z).re ∂μ) = _
    rw [integral_const_mul]
  have hFm : Measurable F := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hTranslate (x : UnitTorus) :
      (∫ y,‖F (x,y)‖) = ∫ y,‖F (0,y)‖ := by
    let g (y : UnitTorus) := ‖F (0,y)‖
    have hg : Measurable g := (hFm.comp (measurable_const.prodMk measurable_id)).norm
    have hp : MeasurePreserving (fun y : UnitTorus ↦ y-x) ν ν := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right ν (-x)
    have hMap := integral_map hp.measurable.aemeasurable (hg.aestronglyMeasurable (μ := Measure.map _ ν))
    rw [hp.map_eq] at hMap
    simp_rw [hSta x]
    exact hMap.symm
  have hΨ (z : Z) : ‖ψ z*F z‖ ≤ (K*‖f z.1‖)*‖F z‖ := by
    have he : ψ z = f z.1*k z.2 := by
      simp only [ψ,physicalCoarseTensorTest,ContinuousMap.coe_mk,Fintype.sum_unique,one_mul]
    rw [he,norm_mul,norm_mul,mul_comm ‖f z.1‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hSup _) (norm_nonneg _)) (norm_nonneg _)
  have hCompare (x : UnitTorus) (hIx : Integrable (fun y : UnitTorus ↦ ψ (x,y)*F (x,y))) :
      ‖∫ y, ψ (x,y)*F (x,y)‖ ≤ (K*‖f x‖)*(∫ y,‖F (0,y)‖) := by
    have hFpoint (y : UnitTorus) : ‖F (x,y)‖ ≤ D*M := by
      have h' : ∀ᵐ ω ∂μ, ‖(physicalHeatSmoothedKernel ht (V ω) (x,y)).re‖ ≤ D*M := by
        filter_upwards [hBound] with ω hω
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (physicalHeatSmoothedKernel ht (V ω) (x,y))).trans
          ((hKer (V ω) (x,y)).trans (mul_le_mul_of_nonneg_left hω hD))
      have h := norm_integral_le_of_norm_le_const (μ := μ) h'
      simpa only [measureReal_univ_eq_one,mul_one] using h
    have hFx : Integrable (fun y : UnitTorus ↦ ‖F (x,y)‖) :=
      (integrable_const (D*M)).mono' ((hFm.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
        (.of_forall fun y ↦ by simpa only [norm_norm] using hFpoint y)
    refine (norm_integral_le_of_norm_le (hFx.const_mul (K*‖f x‖)) (.of_forall fun y ↦ hΨ (x,y))).trans_eq ?_
    rw [integral_const_mul,hTranslate]
  rw [hMean,← Real.norm_eq_abs,integral_prod _ hFI]
  have hFub := Integrable.prod_right_ae hFI
  have hFint := f.continuous.norm.integrable_of_hasCompactSupport (μ := (volume : Measure UnitTorus))
    (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_of_norm_le ((hFint.const_mul K).mul_const (∫ y,‖F (0,y)‖)) ?_).trans_eq ?_
  · exact hFub.mono fun x hx ↦ hCompare x hx
  · rw [integral_mul_const,integral_const_mul]

end FixedMass
