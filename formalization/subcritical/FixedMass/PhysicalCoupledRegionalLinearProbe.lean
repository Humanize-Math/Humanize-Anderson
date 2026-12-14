import FixedMass.PhysicalCoupledGaussianExtraProbe
import FixedMass.PhysicalCoupledLinearPhaseError

/-! The retained linear probe is orthogonal to the common Gaussian
direction. Its discarded piece has variance proportional to the
volume of the resampling and damping regions. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledRegionalLinearProbe_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem whiteNoiseRegionalTest_norm_sq_le {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    (A : Set X) (hA : MeasurableSet A) (f : Lp ℝ 2 ρ) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ x ∂ρ, |f x| ≤ M) :
    ‖whiteNoiseRegionalTest A hA f‖^2 ≤ M^2*ρ.real A := by
  let g := whiteNoiseRegionalTest A hA f
  have hgI : Integrable (fun x ↦ g x ^ 2) ρ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hI : Integrable (A.indicator (fun _ : X ↦ M^2)) ρ := (integrable_const _).indicator hA
  have hp : ∀ᵐ x ∂ρ, g x^2 ≤ A.indicator (fun _ : X ↦ M^2) x := by
    filter_upwards [whiteNoiseRegionalTest_coe A hA f,hBound] with x hx hBx
    change g x = A.indicator f x at hx
    rw [hx]
    by_cases h : x ∈ A
    · rw [indicator_of_mem h,indicator_of_mem h]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hBx 2
    · simp [h]
  change ‖g‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  have hSq : (fun x ↦ ⟪g x,g x⟫_ℝ) = fun x ↦ g x^2 := by
    funext x
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [hSq]
  refine (integral_mono_ae hgI hI hp).trans_eq ?_
  rw [integral_indicator_const _ hA]
  simp only [smul_eq_mul,mul_comm]

theorem inner_pairedLocalCube_retained_probe_eq_zero (r : ℝ) (A T : Set UnitTorus)
    (hA : MeasurableSet A) (hT : MeasurableSet T) (f : RealTorusL2) :
    let f₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl f
    ⟪pairedLocalCubeGaussianDirection r A T hA hT,pairedOriginalGaussianTest f₀⟫_ℝ = 0 := by
  intro f₀
  rw [inner_pairedLocalCubeGaussianDirection_originalTest,MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [localCubeGaussianDirection_coe r T hT,whiteNoiseRegionalTest_coe (A∪T)ᶜ (hA.union hT).compl f]
    with x hx hfx
  change f₀ x = (A∪T)ᶜ.indicator f x at hfx
  rw [hx,hfx]
  by_cases h : x ∈ T
  · rw [indicator_of_not_mem (show x ∉ (A∪T)ᶜ from fun h' ↦ h' (Or.inr h))]
    exact inner_zero_right _
  · rw [indicator_of_not_mem h]
    simp

theorem ae_pairedLocalCube_retained_probe_eq_resampled
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T) (f : RealTorusL2) :
    let f₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl f
    (fun p ↦ (regionalResampledWhiteNoise W V Aᶜ hA.compl).evaluate f₀ p) =ᵐ[P.prod Q]
      fun p ↦ W.evaluate f₀ p.1 := by
  intro f₀
  apply regionalResampledWhiteNoise_evaluate_inside W V Aᶜ hA.compl f₀
  filter_upwards [whiteNoiseRegionalTest_coe (A∪T)ᶜ (hA.union hT).compl f] with x hx hx'
  change f₀ x = (A∪T)ᶜ.indicator f x at hx
  rw [hx,indicator_of_not_mem (show x ∉ (A∪T)ᶜ from fun hz ↦ hx' (fun hA' ↦ hz (Or.inl hA')))]

theorem pairedLocalCube_retained_probe_coordinate_prod
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T) (f : RealTorusL2) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let t := pairedLocalCubeCoordinate W V r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let f₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl f
    let F (p : Ω × Ξ) := (U p,W.evaluate f₀ p.1)
    (P.prod Q).map (fun p ↦ (F p,t p)) =
      ((P.prod Q).map F).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) := by
  intro U t c f₀ F
  let ℓ := pairedOriginalGaussianTest f₀
  let Z (p : Ω × Ξ) := (U p,pairedWhiteNoiseEvaluate W V ℓ p)
  have hLaw := pairedLocalCubeMollifiedRemainder_extraProbe_coordinate_prod φ W V hε hr A T hA hT hVol ℓ
    (inner_pairedLocalCube_retained_probe_eq_zero r A T hA hT f)
  have hZF : Z =ᵐ[P.prod Q] F :=
    (pairedWhiteNoiseEvaluate_originalTest_ae W V f₀).mono fun _ h ↦ Prod.ext rfl h
  have hZF' : (fun p ↦ (Z p,t p)) =ᵐ[P.prod Q] fun p ↦ (F p,t p) := hZF.mono fun _ h ↦ Prod.ext h rfl
  have hZLaw : (P.prod Q).map (fun p ↦ (Z p,t p)) =
      ((P.prod Q).map Z).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) := hLaw
  rwa [Measure.map_congr hZF',Measure.map_congr hZF] at hZLaw

theorem measurePreserving_pairedLocalCube_retained_probe_independent_data
    {Ω Ξ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Measure Λ) [IsProbabilityMeasure M]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T) (f : RealTorusL2) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let t := pairedLocalCubeCoordinate W V r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let f₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl f
    let F (p : Ω × Ξ) := (U p,W.evaluate f₀ p.1)
    MeasurePreserving (Prod.map (fun p ↦ (F p,t p)) (id : Λ → Λ)) ((P.prod Q).prod M)
      ((((P.prod Q).map F).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod M) := by
  intro U t c f₀ F
  have hU : Measurable U := measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
  have hF : Measurable F := hU.prodMk ((W.measurable_evaluate f₀).comp measurable_fst)
  have ht : Measurable t := measurable_pairedWhiteNoiseEvaluate W V _
  have hLaw := pairedLocalCube_retained_probe_coordinate_prod φ W V hε hr A T hA hT hVol f
  exact (⟨hF.prodMk ht,hLaw⟩ : MeasurePreserving (fun p ↦ (F p,t p)) (P.prod Q)
    (((P.prod Q).map F).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal))).prod (MeasurePreserving.id M)

theorem whiteNoise_evaluate_gaussianReal_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (f : RealTorusL2) :
    P.map (W.evaluate f) = gaussianReal 0 (‖f‖^2).toNNReal := by
  let e := pairedOriginalGaussianTest f
  have h := pairedWhiteNoiseEvaluate_gaussianLaw W W e
  have hNorm : ‖e‖^2 = ‖f‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖f‖^2+‖(0 : RealTorusL2)‖^2 = _
    simp
  rw [hNorm,Measure.map_congr (pairedWhiteNoiseEvaluate_originalTest_ae W W f)] at h
  change (P.prod P).map (W.evaluate f ∘ Prod.fst) = _ at h
  rwa [← Measure.map_map (W.measurable_evaluate f) measurable_fst,Measure.map_fst_prod,measure_univ,one_smul] at h

end
end FixedMass
