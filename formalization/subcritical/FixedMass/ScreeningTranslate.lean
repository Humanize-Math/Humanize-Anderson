import FixedMass.ScreeningRayleigh
import PAM4D.TorusOperatorTranslation
import PAM4D.TaggedStochasticFourier

/-! Strong continuity of physical translations and moving screening tests. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuous_unitTorusTranslation (u : UnitTorusL2) :
    Continuous (fun x : UnitTorus ↦ torusTranslationIsometry x u) := by
  let e := torusOperatorFourierBasis 1
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hL := e.hasSum_repr u
  change Tendsto (fun s : Finset (Grid 4) ↦ ∑ k ∈ s, e.repr u k • e k) atTop (𝓝 u) at hL
  have hA := (Metric.tendsto_nhds.mp hL) (ε / 3) (by linarith)
  obtain ⟨s, hs⟩ := hA.exists
  let v : UnitTorusL2 := ∑ k ∈ s, e.repr u k • e k
  have hv : dist v u < ε / 3 := hs
  have hc : Continuous (fun y : UnitTorus ↦ torusTranslationIsometry y v) := by
    have hF (y : UnitTorus) : torusTranslationIsometry y v =
        ∑ k ∈ s, e.repr u k • (compactTorusCharacter 1 k y • e k) := by
      simp only [v, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (e.repr u k • ·) ?_
      simpa only [e, torusOperatorFourierBasis_apply] using torusTranslationIsometry_mode y k
    simp_rw [hF]
    exact continuous_finset_sum _ (fun k _ ↦ continuous_const.smul
      ((compactTorusCharacter_continuous 1 k).smul continuous_const))
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousAt_iff.mp hc.continuousAt (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  let tx := torusTranslationIsometry x
  let ty := torusTranslationIsometry y
  have hbeg : dist (ty u) (ty v) < ε / 3 := by
    rw [ty.isometry.dist_eq, dist_comm]
    exact hv
  have hend : dist (tx v) (tx u) < ε / 3 := by
    rw [tx.isometry.dist_eq]
    exact hv
  have hmid : dist (ty v) (tx v) < ε / 3 := hδv hy
  exact (dist_triangle4 (ty u) (ty v) (tx v) (tx u)).trans_lt (by linarith)

def unitTorusTranslateGraph (x : UnitTorus) : UnitTorusH1Ambient ≃ₜ UnitTorusH1Ambient where
  toFun p := (torusTranslationIsometry x p.1, fun j ↦ torusTranslationIsometry x (p.2 j))
  invFun p := ((torusTranslationIsometry x).symm p.1, fun j ↦ (torusTranslationIsometry x).symm (p.2 j))
  left_inv p := by
    simp only [LinearIsometryEquiv.symm_apply_apply, Prod.eta]
  right_inv p := by
    simp only [LinearIsometryEquiv.apply_symm_apply, Prod.eta]
  continuous_toFun := ((torusTranslationIsometry x).continuous.comp continuous_fst).prodMk
    (continuous_pi fun j ↦ (torusTranslationIsometry x).continuous.comp
      ((continuous_apply j).comp continuous_snd))
  continuous_invFun := ((torusTranslationIsometry x).symm.continuous.comp continuous_fst).prodMk
    (continuous_pi fun j ↦ (torusTranslationIsometry x).symm.continuous.comp
      ((continuous_apply j).comp continuous_snd))

private theorem unitTorusTranslation_repr (x : UnitTorus) (u : UnitTorusL2) (k : Grid 4) :
    unitTorusFourier (torusTranslationIsometry x u) k =
      star (compactTorusCharacter 1 k (-x)) * unitTorusFourier u k := by
  let e := torusOperatorFourierBasis 1
  let T := torusTranslationIsometry x
  change e.repr (T u) k = star _ * e.repr u k
  simp only [HilbertBasis.repr_apply_apply]
  have h := T.inner_map_map (T.symm (e k)) u
  rw [T.apply_symm_apply] at h
  nth_rw 1 [h]
  rw [show T.symm (e k) = compactTorusCharacter 1 k (-x) • e k by
    simpa only [T, torusTranslationIsometry_symm, e, torusOperatorFourierBasis_apply] using
      torusTranslationIsometry_mode (-x) k, inner_smul_left]
  rfl

theorem unitTorusTranslateGraph_mem_weakGradient (x : UnitTorus) {p : UnitTorusH1Ambient}
    (hp : p ∈ unitTorusWeakGradientGraph) :
    unitTorusTranslateGraph x p ∈ unitTorusWeakGradientGraph := by
  intro j k
  change unitTorusFourier (torusTranslationIsometry x (p.2 j)) k =
    (Complex.I * (periodicFrequency 1 k j : ℂ)) * unitTorusFourier (torusTranslationIsometry x p.1) k
  rw [unitTorusTranslation_repr, unitTorusTranslation_repr, hp j k]
  ring

theorem graphFreeEnergy_translate (m : ℝ) (x : UnitTorus) (p : UnitTorusH1Ambient) :
    graphFreeEnergy m (unitTorusTranslateGraph x p) = graphFreeEnergy m p := by
  change m * ‖torusTranslationIsometry x p.1‖ ^ 2 +
    ∑ j : Fin 4, ‖torusTranslationIsometry x (p.2 j)‖ ^ 2 = _
  simp only [LinearIsometryEquiv.norm_map, graphFreeEnergy]

private def unitTorusShiftFunction (x : UnitTorus) (F : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  F.comp ⟨fun z ↦ z - x, continuous_id.sub continuous_const⟩

private theorem unitTorusShiftFunction_smooth (x : UnitTorus) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))) :
    ContDiff ℝ ∞ (fun z ↦ unitTorusShiftFunction x F (torusProjection4 1 z)) := by
  have h := hF.comp (contDiff_id.sub (contDiff_const (c := torusRepresentative4 1 x)))
  convert h using 1
  funext z
  change F (torusProjection4 1 z - x) = F (torusProjection4 1 (z - torusRepresentative4 1 x))
  rw [torusProjection4_sub, torusProjection4_representative]

theorem torusTranslationIsometry_coe (x : UnitTorus) (u : UnitTorusL2) :
    ⇑(torusTranslationIsometry x u) =ᵐ[(volume : Measure UnitTorus)] fun z ↦ u (z - x) := by
  have h : MeasurePreserving (fun z : UnitTorus ↦ z - x) volume volume := by
    simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-x))
  exact Lp.coeFn_compMeasurePreserving u h

private theorem torusInitialDataL2_shift (x : UnitTorus) (F : C(UnitTorus, ℂ)) :
    torusInitialDataL2 (unitTorusShiftFunction x F) = torusTranslationIsometry x (torusInitialDataL2 F) := by
  have h : MeasurePreserving (fun z : UnitTorus ↦ z - x) volume volume := by
    simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-x))
  have hL2 (A : C(UnitTorus, ℂ)) : ⇑(torusInitialDataL2 A) =ᵐ[(volume : Measure UnitTorus)] A :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure UnitTorus) A
  apply Lp.ext
  filter_upwards [hL2 (unitTorusShiftFunction x F),
    torusTranslationIsometry_coe x (torusInitialDataL2 F),
    h.quasiMeasurePreserving.ae (hL2 F)]
    with z hz ht hf
  rw [hz, ht, hf]
  rfl

private theorem unitTorusTranslateGraph_smooth (x : UnitTorus) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))) :
    unitTorusTranslateGraph x (unitTorusSmoothGraph F hF) =
      unitTorusSmoothGraph (unitTorusShiftFunction x F) (unitTorusShiftFunction_smooth x F hF) := by
  have h := torusInitialDataL2_shift x F
  refine Prod.ext h.symm (funext fun j ↦ ?_)
  let e := (torusOperatorFourierBasis 1).repr
  apply e.injective
  apply lp.ext
  funext k
  let G := unitTorusShiftFunction x F
  let hG := unitTorusShiftFunction_smooth x F hF
  change unitTorusFourier (torusTranslationIsometry x (unitCutoffJetL2 F hF j 1)) k =
    unitTorusFourier (unitCutoffJetL2 G hG j 1) k
  have hCoeff (A : C(UnitTorus, ℂ)) (hA : ContDiff ℝ ∞ (fun z ↦ A (torusProjection4 1 z))) :
      unitTorusFourier (unitCutoffJetL2 A hA j 1) k =
        (Complex.I * (periodicFrequency 1 k j : ℂ)) * unitTorusFourier (torusInitialDataL2 A) k := by
    simpa only [unitTorusFourier, pow_one] using unitCutoffJetL2_repr A hA j 1 k
  rw [unitTorusTranslation_repr, hCoeff, hCoeff, show torusInitialDataL2 G = _ from h,
    unitTorusTranslation_repr]
  ring

private theorem unitTorusTranslateGraph_mapsTo_H10 (x : UnitTorus) (G : Set UnitTorus) :
    MapsTo (unitTorusTranslateGraph x) (unitTorusH10 G) (unitTorusH10 ((fun z ↦ z - x) ⁻¹' G)) := by
  let T := unitTorusTranslateGraph x
  have hMaps : MapsTo T
      {p | ∃ (F : C(UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))),
        tsupport (F : UnitTorus → ℂ) ⊆ G ∧ p = unitTorusSmoothGraph F hF}
      {p | ∃ (F : C(UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))),
        tsupport (F : UnitTorus → ℂ) ⊆ (fun z ↦ z - x) ⁻¹' G ∧ p = unitTorusSmoothGraph F hF} := by
    intro p hp
    obtain ⟨F, hF, hSupp, rfl⟩ := hp
    refine ⟨unitTorusShiftFunction x F, unitTorusShiftFunction_smooth x F hF, ?_,
      unitTorusTranslateGraph_smooth x F hF⟩
    have hc : Continuous (fun z : UnitTorus ↦ z - x) := continuous_id.sub continuous_const
    exact (hc.closure_preimage_subset (Function.support (F : UnitTorus → ℂ))).trans
      (preimage_mono hSupp)
  intro p hp
  have h := closure_mono hMaps.image_subset
  exact h ((image_closure_subset_closure_image T.continuous) (mem_image_of_mem T hp))

def unitTorusTranslateRayleighTest (x : UnitTorus) (G : Set UnitTorus) :
    unitTorusRayleighTest G ≃ unitTorusRayleighTest ((fun z ↦ z - x) ⁻¹' G) where
  toFun p := ⟨unitTorusTranslateGraph x p.1,
    unitTorusTranslateGraph_mapsTo_H10 x G p.2.1, ((torusTranslationIsometry x).norm_map _).trans p.2.2⟩
  invFun p := by
    have h := unitTorusTranslateGraph_mapsTo_H10 (-x) ((fun z ↦ z - x) ⁻¹' G) p.2.1
    rw [show (fun z : UnitTorus ↦ z - -x) ⁻¹' ((fun z ↦ z - x) ⁻¹' G) = G by ext z; simp] at h
    exact ⟨unitTorusTranslateGraph (-x) p.1, h, ((torusTranslationIsometry (-x)).norm_map _).trans p.2.2⟩
  left_inv p := by
    apply Subtype.ext
    change (unitTorusTranslateGraph (-x)) (unitTorusTranslateGraph x p.1) = p.1
    simpa only [unitTorusTranslateGraph, torusTranslationIsometry_symm] using
      (unitTorusTranslateGraph x).symm_apply_apply p.1
  right_inv p := by
    apply Subtype.ext
    change (unitTorusTranslateGraph x) (unitTorusTranslateGraph (-x) p.1) = p.1
    simpa only [unitTorusTranslateGraph, torusTranslationIsometry_symm] using
      (unitTorusTranslateGraph x).apply_symm_apply p.1

private theorem graphScreenedEnergy_translate {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (x : UnitTorus) (p : UnitTorusH1Ambient) :
    graphScreenedEnergy m τ hm hτ U (unitTorusTranslateGraph x p) =
      graphScreenedEnergy m τ hm hτ (torusTranslateOperator (-x) U) p := by
  let T := torusTranslationIsometry x
  let L := freeCorrection m τ hm hτ
  let C := torusTranslateOperator (-x)
  have hL : C L = L := torusTranslateOperator_fourierMultiplier (-x) _ _ _
  have hC : ∀ A : UnitTorusOperator, C A p.1 = T.symm (A (T p.1)) := by
    intro A
    simp only [C, torusTranslateOperator_apply, torusTranslationIsometry_symm, neg_neg, T]
  rw [graphScreenedEnergy, graphScreenedEnergy, graphFreeEnergy_translate]
  congr 1
  have h : ⟪T p.1, (L - U) (T p.1)⟫_ℂ = ⟪p.1, (C L - C U) p.1⟫_ℂ := by
    simp only [ContinuousLinearMap.sub_apply, hC, ← map_sub]
    rw [← T.inner_map_map p.1 (T.symm (L (T p.1) - U (T p.1))), T.apply_symm_apply]
  exact congrArg Complex.re (by simpa only [hL] using h)

theorem unitTorusLocalEnergy_translate {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (x : UnitTorus) (G : Set UnitTorus) :
    unitTorusLocalEnergy m τ hm hτ U ((fun z ↦ z - x) ⁻¹' G) =
      unitTorusLocalEnergy m τ hm hτ (torusTranslateOperator (-x) U) G := by
  let T := unitTorusTranslateRayleighTest x G
  let f (p : unitTorusRayleighTest ((fun z ↦ z - x) ⁻¹' G)) := τ * graphScreenedEnergy m τ hm hτ U p.1
  have hRange : range (f ∘ T) = range f := T.surjective.range_comp f
  unfold unitTorusLocalEnergy
  change sInf (range f) = _
  rw [← hRange]
  change (⨅ p : unitTorusRayleighTest G, τ * graphScreenedEnergy m τ hm hτ U (unitTorusTranslateGraph x p.1)) = _
  simp_rw [graphScreenedEnergy_translate hm hτ U x]

theorem continuous_unitTorusTranslation_apply :
    Continuous (fun z : UnitTorus × UnitTorusL2 ↦ torusTranslationIsometry z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hV : ∀ᶠ p : UnitTorus × UnitTorusL2 in 𝓝 z, dist p.2 z.2 < ε / 2 :=
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds _ (by linarith))
  have hX : ∀ᶠ p : UnitTorus × UnitTorusL2 in 𝓝 z,
      dist (torusTranslationIsometry p.1 z.2) (torusTranslationIsometry z.1 z.2) < ε / 2 :=
    ((continuous_unitTorusTranslation z.2).comp continuous_fst).continuousAt.eventually
      (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [hV, hX] with p hp hv
  have h := dist_triangle (torusTranslationIsometry p.1 p.2)
    (torusTranslationIsometry p.1 z.2) (torusTranslationIsometry z.1 z.2)
  rw [(torusTranslationIsometry p.1).isometry.dist_eq] at h
  linarith only [h, hp, hv]

theorem measurable_movingUnitTorusLocalEnergy {Ω : Type*} [MeasurableSpace Ω]
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (U : Ω → UnitTorusOperator) (G : Set UnitTorus)
    (centre : Ω → UnitTorus) (hCentre : Measurable centre)
    (hApply : ∀ u, Measurable (fun sample ↦ U sample u)) :
    Measurable (fun sample ↦ unitTorusLocalEnergy m τ hm hτ (U sample)
      ((fun z ↦ z - centre sample) ⁻¹' G)) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  simp_rw [unitTorusLocalEnergy_translate hm hτ]
  apply measurable_unitTorusLocalEnergy hm hτ
  intro u
  have hT : Measurable (fun sample ↦ torusTranslationIsometry (centre sample) u) :=
    (continuous_unitTorusTranslation u).measurable.comp hCentre
  have hA := measurable_operator_apply_random U hApply hT
  have hPair : Measurable (fun sample ↦ (-centre sample, U sample (torusTranslationIsometry (centre sample) u))) :=
    hCentre.neg.prodMk hA
  simpa only [torusTranslateOperator_apply, torusTranslationIsometry_symm, neg_neg] using
    continuous_unitTorusTranslation_apply.measurable.comp hPair

end FixedMass
