import FixedMass.ScreeningPhysicalPatchForms

/-! Smoothly cut off Fourier-domain vectors are admissible physical
Dirichlet patch tests. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

def unitTorusDomainGraph (u : UnitTorusDomain) : UnitTorusH1Ambient :=
  ((u : UnitTorusL2), fun j => unitDomainDerivative j u)

theorem unitTorusDomainGraph_mem (u : UnitTorusDomain) :
    unitTorusDomainGraph u ∈ unitTorusWeakGradientGraph := by
  intro j k
  exact unitDomainDerivative_repr j u k

theorem unitTorusDomainGraph_screenedEnergy {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (u : UnitTorusDomain) :
    graphScreenedEnergy m τ hm hτ U (unitTorusDomainGraph u) =
      (⟪(u : UnitTorusL2), screenedOperator m τ hm hτ U u⟫_ℂ).re := by
  rw [graphScreenedEnergy_eq_form m τ hm hτ U (unitTorusDomainGraph_mem u)]
  exact screenedFormEnergy_on_domain hm hτ U u

private def patchSmoothMode (k : Grid 4) : C(UnitTorus, ℂ) :=
  ⟨torusOperatorModeFn 1 k, torusSmoothMode_continuous k⟩

private theorem patchSmoothMode_contDiff (k : Grid 4) :
    ContDiff ℝ ∞ (fun x => patchSmoothMode k (torusProjection4 1 x)) := by
  simp only [patchSmoothMode, ContinuousMap.coe_mk, torusOperatorModeFn, torusProjection4,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  apply contDiff_const.mul
  apply contDiff_prod
  intro j _
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)))

private theorem patchSmoothMode_toLp (k : Grid 4) :
    torusInitialDataL2 (patchSmoothMode k) = torusOperatorMode 1 k := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) (patchSmoothMode k),
    torusOperatorMode_coe (L := 1) k] with x hx hy
  exact hx.trans hy.symm

private theorem patchMultiply_toLp (χ F : C(UnitTorus, ℂ)) :
    torusInitialDataL2 (χ * F) = torusMultiplication χ (torusInitialDataL2 F) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) (χ * F),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) F,
    torusMultiplication_coe χ (torusInitialDataL2 F)] with x hx hf hm
  exact hx.trans (hm.trans (congrArg (χ x * ·) hf)).symm

theorem unitTorusDomainGraph_cutoff_mem (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    {G : Set UnitTorus} (hSupp : tsupport (χ : UnitTorus → ℂ) ⊆ G) (u : UnitTorusDomain) :
    unitTorusDomainGraph (unitDomainCutoff χ hχ u) ∈ unitTorusH10 G := by
  let e := torusOperatorFourierBasis 1
  let S := bareGreen 1 zero_lt_one
  have hS := bareGreen_isDomainInverse 1 zero_lt_one
  let f := bareDomainOperator 1 u
  have hf : f = torusFreeGenerator 1 u := by simp [f, bareDomainOperator]
  have hSu : S f = (u : UnitTorusL2) := hS.inverse_apply u
  let v (s : Finset (Grid 4)) : UnitTorusL2 := ∑ k ∈ s, e.repr f k • e k
  have hV : Tendsto v atTop (𝓝 f) := e.hasSum_repr f
  let w (s : Finset (Grid 4)) : UnitTorusDomain := ⟨S (v s), hS.inDomain (v s)⟩
  have hGen (s : Finset (Grid 4)) : torusFreeGenerator 1 (w s) = v s := by
    have h := hS.apply_inverse (v s)
    simpa [w, bareDomainOperator] using h
  have h1 : Tendsto (fun s => (unitDomainCutoff χ hχ (w s) : UnitTorusL2)) atTop
      (𝓝 (unitDomainCutoff χ hχ u : UnitTorusL2)) := by
    simp only [unitDomainCutoff_coe]
    rw [← hSu]
    exact ((torusMultiplication χ).continuous.tendsto (S f)).comp ((S.continuous.tendsto f).comp hV)
  have h2 (j : Fin 4) : Tendsto (fun s => unitDomainDerivative j (unitDomainCutoff χ hχ (w s))) atTop
      (𝓝 (unitDomainDerivative j (unitDomainCutoff χ hχ u))) := by
    simp only [unitDomainDerivative_unitDomainCutoff χ hχ]
    change Tendsto (fun s => torusMultiplication χ (unitDerivativeGreen j (torusFreeGenerator 1 (w s))) +
      unitCutoffJetMultiplier χ hχ j 1 (S (v s))) atTop
        (𝓝 (torusMultiplication χ (unitDerivativeGreen j (torusFreeGenerator 1 u)) +
          unitCutoffJetMultiplier χ hχ j 1 (u : UnitTorusL2)))
    simp only [hGen, ← hf, ← hSu]
    exact ((((torusMultiplication χ).continuous.tendsto _).comp
      ((unitDerivativeGreen j).continuous.tendsto _)).comp hV).add
      ((((unitCutoffJetMultiplier χ hχ j 1).continuous.tendsto _).comp (S.continuous.tendsto _)).comp hV)
  have hBoth : Tendsto (fun s => unitTorusDomainGraph (unitDomainCutoff χ hχ (w s))) atTop
      (𝓝 (unitTorusDomainGraph (unitDomainCutoff χ hχ u))) :=
    h1.prodMk_nhds (tendsto_pi_nhds.mpr h2)
  apply isClosed_closure.mem_of_tendsto hBoth
  apply Eventually.of_forall
  intro s
  let F : C(UnitTorus, ℂ) := ∑ k ∈ s,
    (e.repr f k * torusFreeResolventSymbol 1 1 k) • patchSmoothMode k
  have hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)) := by
    simpa only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply] using
      (ContDiff.sum fun k (_ : k ∈ s) =>
        (patchSmoothMode_contDiff k).const_smul (e.repr f k * torusFreeResolventSymbol 1 1 k))
  have hFLp : torusInitialDataL2 F = (w s : UnitTorusL2) := by
    change (ContinuousMap.toLp (𝕜 := ℂ) 2 (volume : Measure UnitTorus)) F = S (v s)
    simp only [F, v, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    have hMode : S (e k) = torusFreeResolventSymbol 1 1 k • torusOperatorMode 1 k := by
      rw [show e k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k]
      exact torusFreeResolvent_mode ..
    rw [hMode, smul_smul]
    exact congrArg (_ • ·) (patchSmoothMode_toLp k)
  have hCF : ContDiff ℝ ∞ (fun x => (χ * F) (torusProjection4 1 x)) := hχ.mul hF
  have hCut : (⟨torusInitialDataL2 (χ * F), unitSmooth_mem_domain (χ * F) hCF⟩ : UnitTorusDomain) =
      unitDomainCutoff χ hχ (w s) := by
    apply Subtype.ext
    change torusInitialDataL2 (χ * F) = torusMultiplication χ (w s : UnitTorusL2)
    rw [patchMultiply_toLp, hFLp]
  apply subset_closure
  refine ⟨χ * F, hCF, tsupport_mul_subset_left.trans hSupp, ?_⟩
  rw [← hCut]
  apply Prod.ext
  · rfl
  · funext j
    exact unitDomainDerivative_unitSmooth (χ * F) hCF j

/-- A physical cutoff test inherits the good/bad-patch estimate in the
original common operator domain. -/
theorem physicalScreeningAdvance_cutoff_gap {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) (sample : Ω)
    (hWidth : 0 ≤ q.width) (hδ : 0 < q.delta) (hδSmall : 3 * q.delta ≤ 2)
    (hMarks : ∀ j, ((c sample).2 j).2 ≤ 1) {y : UnitTorus}
    (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hSupp : tsupport (χ : UnitTorus → ℂ) ⊆ Metric.closedBall y (q.width / 8)) (u : UnitTorusDomain)
    (hBefore : ∀ v : UnitTorusDomain, (q.delta / q.radius ^ 2) * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U.operator sample) v⟫_ℂ).re) :
    let v := unitDomainCutoff χ hχ u
    (4 * q.delta / q.radius ^ 2) * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2), screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)
        ((U.advance m hm q c hc).operator sample) v⟫_ℂ).re := by
  let v := unitDomainCutoff χ hχ u
  let τ := q.radius ^ 2
  have hτ : 0 < τ := pow_pos q.radius_pos 2
  let p := unitTorusDomainGraph v
  have hPre : (q.delta / τ) * ‖p.1‖ ^ 2 ≤ graphScreenedEnergy m τ hm hτ (U.operator sample) p :=
    (hBefore v).trans_eq (unitTorusDomainGraph_screenedEnergy hm hτ (U.operator sample) v).symm
  have hPatch : (4 * q.delta / τ) * ‖p.1‖ ^ 2 ≤
      graphScreenedEnergy m τ hm hτ ((U.advance m hm q c hc).operator sample) p :=
    physicalScreeningAdvance_patch_gap m hm q U c hc sample hWidth hδ hδSmall hMarks
      (unitTorusDomainGraph_cutoff_mem χ hχ hSupp u) hPre
  exact hPatch.trans_eq (unitTorusDomainGraph_screenedEnergy hm hτ ((U.advance m hm q c hc).operator sample) v)

end FixedMass
