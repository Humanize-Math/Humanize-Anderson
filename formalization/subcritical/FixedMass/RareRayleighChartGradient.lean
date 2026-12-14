import FixedMass.RareRayleighChartSmooth

/-! The exact directional derivative and its rescaled energy on the
bounded-zoom chart. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem unitCutoffJet_one_projection (F : C(UnitTorus, ℂ)) (j : Fin 4) (x : Coordinates 4) :
    unitCutoffJet F j 1 (torusProjection4 1 x) =
      fderiv ℝ (fun y => F (torusProjection4 1 y)) x (Pi.single j 1) := by
  let g (y : Coordinates 4) := F (torusProjection4 1 y)
  let y := torusRepresentative4 1 (torusProjection4 1 x)
  have hy : torusProjection4 1 x = torusProjection4 1 y :=
    (torusProjection4_representative 1 _).symm
  obtain ⟨k,hk⟩ := torusProjection4_eq_lift 1 hy
  have hShift : (fun z => g (z+gridPoint 1 k)) = g := by
    funext z
    exact congrArg F (torusProjection4_add_grid 1 z k)
  have hF := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := y) (gridPoint 1 k)
  rw [hShift,← hk] at hF
  change fderiv ℝ g y (Pi.single j 1) = fderiv ℝ g x (Pi.single j 1)
  exact congrArg (· (Pi.single j 1)) hF

theorem rareRayleighSmoothDilation_fderiv (L : ℝ) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (x d : Coordinates 4) :
    fderiv ℝ (rareRayleighSmoothDilation L F) x d =
      L⁻¹ ^ (3 : ℕ)*(fderiv ℝ (fun y => F (torusProjection4 1 y)) (L⁻¹ • x) d).re := by
  let g (y : Coordinates 4) := F (torusProjection4 1 y)
  let c : Coordinates 4 →L[ℝ] Coordinates 4 := L⁻¹ • 1
  have hc : HasFDerivAt c c x := c.hasFDerivAt
  have h := (((Complex.reCLM.hasFDerivAt.comp (c x)
    ((hF.differentiable (by simp) (c x)).hasFDerivAt)).comp x hc).const_mul (L⁻¹ ^ (2 : ℕ))).fderiv
  change fderiv ℝ (fun y => L⁻¹ ^ (2 : ℕ)*(g (c y)).re) x = _ at h
  change fderiv ℝ (fun y => L⁻¹ ^ (2 : ℕ)*(g (c y)).re) x d = _
  rw [h]
  change L⁻¹ ^ (2 : ℕ)*(fderiv ℝ g (L⁻¹ • x) (L⁻¹ • d)).re = _
  rw [map_smul]
  change L⁻¹ ^ (2 : ℕ)*(((L⁻¹ : ℝ) : ℂ)*fderiv ℝ g (L⁻¹ • x) d).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem rareRayleighSmoothLift_fderiv_eq_dilation {L : ℝ} (F : C(UnitTorus, ℂ)) {x : Coordinates 4}
    (hx : x ∈ rareCenteredOpenCell L) :
    fderiv ℝ (rareRayleighSmoothLift L F) x = fderiv ℝ (rareRayleighSmoothDilation L F) x := by
  have hNear : rareRayleighSmoothLift L F =ᶠ[𝓝 x] rareRayleighSmoothDilation L F := by
    filter_upwards [(isOpen_rareCenteredOpenCell L).mem_nhds hx] with y hy
    exact indicator_of_mem (rareCenteredOpenCell_subset L hy) _
  exact hNear.fderiv_eq

theorem rareRayleighSmoothLift_fderiv_off_centeredOpenCell {L r : ℝ} (hL : 0 < L) (hr : r < 1/2)
    {F : C(UnitTorus, ℂ)}
    (hF : tsupport (F : UnitTorus → ℂ) ⊆ torusProjection4 1 '' Metric.closedBall 0 r)
    {x : Coordinates 4} (hx : x ∉ rareCenteredOpenCell L) :
    fderiv ℝ (rareRayleighSmoothLift L F) x = 0 := by
  by_contra hn
  have h := rareRayleighSmoothLift_support hL hr hF
    (support_fderiv_subset (𝕜 := ℝ) hn)
  exact hx (rareClosedBall_subset_centeredOpenCell (show L*r < L/2 by nlinarith only [hL,hr]) h)

theorem rareRayleighSmoothLift_scaled_gradient_le {L r : ℝ} [Fact (0 < L)] (hr : r < 1/2)
    {F : C(UnitTorus, ℂ)}
    (hSmooth : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)))
    (hF : tsupport (F : UnitTorus → ℂ) ⊆ torusProjection4 1 '' Metric.closedBall 0 r) :
    gradientEnergy4 (fun j x => fderiv ℝ (rareRayleighSmoothLift L F) x (Pi.single j 1)) ≤
      ((L^2)⁻¹)*(∑ j : Fin 4, ‖(unitTorusSmoothGraph F hSmooth).2 j‖ ^ (2 : ℕ)) := by
  have hL : 0 < L := Fact.out
  let K := centeredFundamentalCell4 L
  have hK := centeredFundamentalCell4_measurable L
  let P := torusProjection4 L
  have hMP := torusProjection4_centered_measurePreserving L
  unfold gradientEnergy4
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let G (x : Coordinates 4) := fderiv ℝ (rareRayleighSmoothLift L F) x (Pi.single j 1)
  let w := unitCutoffJetL2 F hSmooth j 1
  let v := rareTorusRescaling L w
  have hw : w = (unitTorusSmoothGraph F hSmooth).2 j := rfl
  have hGcont : Continuous G :=
    ((rareRayleighSmoothLift_contDiff hL hr hSmooth hF).continuous_fderiv (by simp)).clm_apply continuous_const
  have hGs : HasCompactSupport G := by
    have hS := (rareRayleighSmoothLift_compactSupport hL hr hF).fderiv (𝕜 := ℝ)
    refine hS.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x h₁ h₂
    apply h₁
    change fderiv ℝ (rareRayleighSmoothLift L F) x = 0 at h₂
    change fderiv ℝ (rareRayleighSmoothLift L F) x (Pi.single j 1) = 0
    rw [h₂,ContinuousLinearMap.zero_apply]
  have hGi : Integrable (fun x => G x ^ (2 : ℕ)) :=
    (hGcont.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_apply] using hGs.mul_right (f' := G))
  have hV : Integrable (fun z => ‖v z‖ ^ (2 : ℕ)) := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  have hP := (hMP.integrable_comp hV.aestronglyMeasurable).mpr hV
  have hDilation := rareTorusDilation_measurePreserving L
  have hAbsolutely : Measure.QuasiMeasurePreserving (rareTorusDilation L) (volume : Measure (PAMTorus L)) volume := by
    refine ⟨hDilation.measurable,?_⟩
    rw [hDilation.map_eq]
    exact Measure.smul_absolutelyContinuous
  have hCoe : ⇑v =ᵐ[(volume : Measure (PAMTorus L))]
      fun z => ((L⁻¹ ^ (2 : ℕ) : ℝ) : ℂ)*unitCutoffJet F j 1 (rareTorusDilation L z) := by
    filter_upwards [rareTorusRescaling_coe L w,
      hAbsolutely.ae (unitCutoffJetL2_coe F hSmooth j 1)] with z hz hz'
    rw [hz,hz']
  have hPoint : ∀ᵐ x ∂(volume.restrict K), G x ^ (2 : ℕ) ≤ (L^2)⁻¹ * ‖v (P x)‖ ^ (2 : ℕ) := by
    filter_upwards [hMP.quasiMeasurePreserving.ae hCoe] with x hx
    by_cases hn : x ∈ rareCenteredOpenCell L
    · rw [show G x = _ from congrArg (· (Pi.single j 1)) (rareRayleighSmoothLift_fderiv_eq_dilation F hn),
        rareRayleighSmoothDilation_fderiv L F hSmooth,hx,rareTorusDilation_projection,
        unitCutoffJet_one_projection,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      have h := Complex.abs_re_le_norm (fderiv ℝ (fun y => F (torusProjection4 1 y))
        (L⁻¹ • x) (Pi.single j 1))
      rw [mul_pow,mul_pow,← inv_pow L]
      have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (pow_nonneg (inv_nonneg.mpr hL.le) 6)
      rw [sq_abs] at h'
      convert h' using 1 <;> ring
    · change (fderiv ℝ (rareRayleighSmoothLift L F) x (Pi.single j (1 : ℝ))) ^ (2 : ℕ) ≤ _
      rw [rareRayleighSmoothLift_fderiv_off_centeredOpenCell hL hr hF hn,ContinuousLinearMap.zero_apply]
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  have hUpper := integral_mono_ae hGi.integrableOn (hP.const_mul ((L^2)⁻¹)) hPoint
  have hRest : (∫ x in K,G x ^ (2 : ℕ)) = ∫ x,G x ^ (2 : ℕ) := by
    rw [← integral_indicator hK]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_not_mem hx]
      change 0 = G x ^ (2 : ℕ)
      rw [show G x = 0 by
        unfold G
        rw [rareRayleighSmoothLift_fderiv_off_centeredOpenCell hL hr hF
          (fun h => hx (rareCenteredOpenCell_subset L h)),ContinuousLinearMap.zero_apply],zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hMap : (∫ x in K,‖v (P x)‖ ^ (2 : ℕ)) = ∫ z,‖v z‖ ^ (2 : ℕ) := by
    have hMeas : AEStronglyMeasurable (fun z => ‖v z‖ ^ (2 : ℕ)) (Measure.map P (volume.restrict K)) := by
      rw [hMP.map_eq]
      exact hV.aestronglyMeasurable
    have h := integral_map hMP.measurable.aemeasurable hMeas
    rw [hMP.map_eq] at h
    exact h.symm
  have hNorm : (∫ z,‖v z‖ ^ (2 : ℕ)) = ‖w‖ ^ (2 : ℕ) := by
    rw [← (rareTorusRescaling L).norm_map w]
    change (∫ z,‖v z‖ ^ (2 : ℕ)) = ‖v‖ ^ (2 : ℕ)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner v v)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (v z)
  change (∫ x in K,G x ^ (2 : ℕ)) ≤
    ∫ x in K,(L^2)⁻¹ * ‖v (P x)‖ ^ (2 : ℕ) at hUpper
  rw [hRest,integral_const_mul,hMap,hNorm,hw] at hUpper
  exact hUpper

end FixedMass
