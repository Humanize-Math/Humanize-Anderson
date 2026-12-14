import FixedMass.PhysicalActivationRareIntake
import FixedMass.RareRayleighBoundedZoomClipping
import FixedMass.RareRayleighScreeningPath
import FixedMass.PhysicalEffectiveKernelReal

/-! Bounded zoom activation excludes the real marked screening path.
The rare event is projected through the original Gaussian marginal by
choosing a candidate configuration with positive conditional mass. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem exists_measurable_positive_fibre_of_product_event
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (E : Set (Ω × Ξ)) (hE : MeasurableSet E) :
    ∃ S : Set Ω, MeasurableSet S ∧ μ.prod ν E ≤ μ S ∧
      ∀ ω ∈ S, ∃ ξ, (ω,ξ) ∈ E := by
  let W (ω : Ω) := ν ((Prod.mk ω) ⁻¹' E)
  let S := {ω | 0 < W ω}
  have hW : Measurable W := measurable_measure_prodMk_left hE
  have hS : MeasurableSet S := measurableSet_lt measurable_const hW
  refine ⟨S,hS,?_,?_⟩
  · rw [Measure.prod_apply hE]
    calc
      _ ≤ ∫⁻ ω, S.indicator (fun _ ↦ (1:ℝ≥0∞)) ω ∂μ := by
        apply lintegral_mono
        intro ω
        by_cases h : ω ∈ S
        · rw [indicator_of_mem h]
          exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := ν))
        · rw [indicator_of_not_mem h]
          exact le_of_not_gt h
      _ = _ := by rw [lintegral_indicator_const hS,one_mul]
  · intro ω hω
    by_contra! h
    have hEmpty : (Prod.mk ω) ⁻¹' E = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      exact h
    change 0 < ν ((Prod.mk ω) ⁻¹' E) at hω
    rw [hEmpty,measure_empty] at hω
    exact (lt_irrefl _) hω

private theorem physicalScreeningOnProduct_operator_sub_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) (f : UnitTorusL2) :
    0 ≤ (⟪f,(U.operator p.1-(physicalScreeningOnProduct m hm U q).operator p) f⟫_ℂ).re := by
  let U₀ : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate)) :=
    U.reindex Prod.fst measurable_fst
  let S (i : Fin n) : ScreeningStep (Ω × (Fin n → UnitTorusCandidate)) :=
    ⟨q i,fun p ↦ p.2 i,(measurable_pi_apply i).comp measurable_snd⟩
  change 0 ≤ (⟪f,(U₀.operator p-(physicalScreeningPath m hm U₀ (List.ofFn S)).operator p) f⟫_ℂ).re
  exact physicalScreeningPath_operator_sub_nonneg m hm U₀ (List.ofFn S) p f

private def physicalOriginActivationEvent {Ω : Type*} [MeasurableSpace Ω]
    {m : ℝ} (hm : 0 < m) (Q : ScreeningRadius) (U : ScreeningPotentialSection Ω) : Set Ω :=
  {p | screeningEnergy m hm Q U p 0 < 5*Q.delta}

set_option maxHeartbeats 850000 in
private theorem measurableSet_physicalOriginActivationEvent {Ω : Type*} [MeasurableSpace Ω]
    {m : ℝ} (hm : 0 < m) (Q : ScreeningRadius) (U : ScreeningPotentialSection Ω) :
    MeasurableSet (physicalOriginActivationEvent hm Q U) := by
  let base : Ω × UnitTorus → ℝ := fun p ↦ screeningEnergy m hm Q U p.1 p.2
  let embed : Ω → Ω × UnitTorus := fun ω ↦ (ω,0)
  have hBase : Measurable base := measurable_screeningEnergy m hm Q U
  have hEmbed : Measurable embed := measurable_prodMk_right (y := (0:UnitTorus))
  change MeasurableSet ((base ∘ embed) ⁻¹' Iio (5*Q.delta))
  exact measurableSet_Iio.preimage (hBase.comp hEmbed)

set_option maxHeartbeats 1300000 in
theorem exists_projected_physical_activation_candidate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℝ} (hm : 0 < m) (L : ℝ) {n : ℕ} (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (Q : ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalScreeningOnProduct m hm U q
    ∃ S : Set Ω, μ {p | screeningEnergy m hm Q V p 0 < 5*Q.delta} ≤ P S ∧
      ∀ ω ∈ S, ∃ y : Fin n → UnitTorusCandidate, screeningEnergy m hm Q V (ω,y) 0 < 5*Q.delta := by
  intro μ V
  let ν' (i : Fin n) : Measure UnitTorusCandidate := poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (ν' i) := fun i ↦
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q i).poissonRate L)
  let ν := Measure.pi ν'
  letI : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure ν'
  let E : Set (Ω × (Fin n → UnitTorusCandidate)) := physicalOriginActivationEvent hm Q V
  have hE : MeasurableSet E := measurableSet_physicalOriginActivationEvent hm Q V
  change ∃ S : Set Ω, (P.prod ν) E ≤ P S ∧ ∀ ω ∈ S, ∃ y, (ω,y) ∈ E
  obtain ⟨S,_,hS,hChoose⟩ := exists_measurable_positive_fibre_of_product_event P ν E hE
  exact ⟨S,hS,hChoose⟩

set_option maxHeartbeats 2600000 in
theorem exists_projected_physical_activation_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℝ} (hm : 0 < m) (L : ℝ) {n : ℕ} (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (Q : ScreeningRadius) (hWidth : 0 < Q.width) (hDelta : 0 < Q.delta) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalScreeningOnProduct m hm U q
    ∃ (S : Set Ω) (B : Ω → UnitTorusOperator),
      μ {p | screeningEnergy m hm Q V p 0 < 5*Q.delta} ≤ P S ∧
      (∀ ω f, 0 ≤ (⟪f,B ω f⟫_ℂ).re) ∧
      (∀ ω f, unitTorusL2Conjugation (B ω f) = B ω (unitTorusL2Conjugation f)) ∧
      ∀ ω ∈ S, ∃ f : unitTorusRayleighTest (Metric.closedBall 0 (Q.width/2)),
        Q.radius^2*graphScreenedEnergy m (Q.radius^2) hm (pow_pos Q.radius_pos 2) (U.operator ω-B ω) f.1 ≤ 6*Q.delta := by
  classical
  intro μ V
  obtain ⟨S,hS,hChoose⟩ := exists_projected_physical_activation_candidate P hm L U q Q
  let F (ω : Ω) : Fin n → UnitTorusCandidate := if h : ω ∈ S then (hChoose ω h).choose else default
  let B (ω : Ω) : UnitTorusOperator := U.operator ω-V.operator (ω,F ω)
  refine ⟨S,B,hS,?_,?_,?_⟩
  · intro ω f
    exact physicalScreeningOnProduct_operator_sub_nonneg m hm U q (ω,F ω) f
  · intro ω f
    change unitTorusL2Conjugation ((U.operator ω-V.operator (ω,F ω)) f) =
      (U.operator ω-V.operator (ω,F ω)) (unitTorusL2Conjugation f)
    rw [ContinuousLinearMap.sub_apply,map_sub,U.operator_conjugation_commutes ω f,
      V.operator_conjugation_commutes (ω,F ω) f,ContinuousLinearMap.sub_apply]
  · intro ω h
    let p : Ω × (Fin n → UnitTorusCandidate) := (ω,F ω)
    have hA : screeningEnergy m hm Q V p 0 < 5*Q.delta := by
      have hF : F ω = (hChoose ω h).choose := dif_pos h
      change screeningEnergy m hm Q V (ω,F ω) 0 < 5*Q.delta
      rw [hF]
      exact (hChoose ω h).choose_spec
    obtain ⟨f,hf⟩ := exists_physicalRayleigh_test_of_screeningEnergy_lt hm Q V p 0 hWidth hDelta hA
    let eval (R : UnitTorusOperator) := Q.radius^2*graphScreenedEnergy m (Q.radius^2) hm
      (pow_pos Q.radius_pos 2) R f.1
    have hOp : U.operator ω-B ω = V.operator p := sub_sub_cancel _ _
    exact ⟨f,(congrArg eval hOp).le.trans hf⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3000 in
theorem physicalActivation_boundedZoom_contradiction_of_clippingTail
    {Ω : Type*} [MeasurableSpace Ω]
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε r C : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s))
    {strength ν m δ β : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hm : 0 < m) (hδ : 0 < δ) (hβ : 0 < β) (hBudget : 6*δ < 1-Real.sqrt (1-ν))
    (hCounterterm : Tendsto (fun n => (r n)^2*C n) atTop (𝓝 0))
    (N : ℕ → ℕ) (q : ∀ n, Fin (N n+1) → ScreeningRadius)
    (hRadius : ∀ n, (q n (Fin.last (N n))).radius = r n)
    (hWidth : ∀ n, (q n (Fin.last (N n))).width = 2*β*r n)
    (hDelta : ∀ n, (q n (Fin.last (N n))).delta = δ) :
    ∀ {Bclip : ℝ} (hBc : 0 ≤ Bclip),
      let U (n : ℕ) := clampedScreeningInitial hBc strength (ε n) (C n)
        (φ.sample (W n) (ε n)) (φ.measurable_sample (W n) (ε n))
      (∀ᶠ n in atTop, P n {ω | clampedPotential Bclip strength (ε n) (φ.sample (W n) (ε n) ω) ≠
        rawPotential strength (ε n) (φ.sample (W n) (ε n) ω)} ≤
          ENNReal.ofReal (Real.exp (-(ldBudget strength ν 0+1)*logCutoff (ε n)))) →
      (∀ a > ldBudget strength ν 0, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-(a*logCutoff (ε n)))) ≤
        let u := q n ∘ Fin.castSucc
        physicalScreeningProductLaw (P n) (logCutoff (ε n)) u
          {p | screeningEnergy m hm (q n (Fin.last (N n))) (physicalScreeningOnProduct m hm (U n) u) p 0 < 5*δ}) →
      False := by
  let cost := ldBudget strength ν 0
  intro Bclip hBc U hRaw hCostLower
  let u (n : ℕ) := q n ∘ Fin.castSucc
  let Q (n : ℕ) := q n (Fin.last (N n))
  let V (n : ℕ) := physicalScreeningOnProduct m hm (U n) (u n)
  have hProject (n : ℕ) : ∃ (S : Set Ω) (B : Ω → UnitTorusOperator),
      physicalScreeningProductLaw (P n) (logCutoff (ε n)) (u n)
        {p | screeningEnergy m hm (Q n) (V n) p 0 < 5*δ} ≤ P n S ∧
      (∀ ω f, 0 ≤ (⟪f,B ω f⟫_ℂ).re) ∧
      (∀ ω f, unitTorusL2Conjugation (B ω f) = B ω (unitTorusL2Conjugation f)) ∧
      ∀ ω ∈ S, ∃ f : unitTorusRayleighTest (Metric.closedBall 0 (β*r n)),
        (r n)^2*graphScreenedEnergy m ((r n)^2) hm (pow_pos (hr₀ n) 2) ((U n).operator ω-B ω) f.1 ≤ 6*δ := by
    have hd : (Q n).delta = δ := hDelta n
    have hr : (Q n).radius = r n := hRadius n
    have hb : (Q n).width/2 = β*r n := by
      change (q n (Fin.last (N n))).width/2 = _
      rw [hWidth n]
      ring
    have hw : 0 < (Q n).width := by
      change 0 < (q n (Fin.last (N n))).width
      rw [hWidth n]
      exact mul_pos (mul_pos (by norm_num) hβ) (hr₀ n)
    have hQd : 0 < (Q n).delta := by rwa [hd]
    obtain ⟨S,B,hS,hNonneg,hReal,hRay⟩ :=
      exists_projected_physical_activation_event (P n) hm (logCutoff (ε n)) (U n) (u n) (Q n)
      hw hQd
    refine ⟨S,B,?_,hNonneg,hReal,?_⟩
    · rw [← hd]
      exact hS
    · intro ω hω
      obtain ⟨f,hf⟩ := hRay ω hω
      have hF : f.1 ∈ unitTorusH10 (Metric.closedBall (0:UnitTorus) (β*r n)) := by
        rw [← hb]
        exact f.2.1
      let g : unitTorusRayleighTest (Metric.closedBall 0 (β*r n)) := ⟨f.1,hF,f.2.2⟩
      refine ⟨g,?_⟩
      let e (w : {w : ℝ // 0 < w}) := w.1^2 * graphScreenedEnergy m (w.1^2) hm
        (pow_pos w.2 2) ((U n).operator ω-B ω) f.1
      have he : e ⟨(Q n).radius,(Q n).radius_pos⟩ = e ⟨r n,hr₀ n⟩ :=
        congrArg e (Subtype.ext hr)
      change e ⟨r n,hr₀ n⟩ ≤ 6*δ
      rw [← hd,← he]
      exact hf
  choose S B hSMeasure hB hBC hRayleigh using hProject
  let bad (n : ℕ) := {ω | clampedPotential Bclip strength (ε n) (φ.sample (W n) (ε n) ω) ≠
    rawPotential strength (ε n) (φ.sample (W n) (ε n) ω)}
  let S' (n : ℕ) := S n \ bad n
  have hLower : ∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*logCutoff (ε n))) ≤ P n (S n) := by
    intro a ha
    filter_upwards [hCostLower a ha] with n hn
    rw [neg_mul]
    exact hn.trans (hSMeasure n)
  have hLower' : ∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*logCutoff (ε n))) ≤ P n (S' n) :=
    retain_rare_rate_on_diff P (fun n ↦ logCutoff (ε n)) hLog (lt_add_one cost) S bad hLower hRaw
  refine rareRayleigh_boundedZoom_physical_contradiction (β := β) hTalenti φ P W ε r C hε₀ hε₁ hr₀ hr₁ hLog hs hScale
    hCounterterm hstrength hcrit hν hν₁ hm hBudget B hB hBC S' hLower' ?_
  intro n ω hω
  have hInitial : (U n).operator ω = rareOriginClampedNoisePotential φ (W n) Bclip strength (ε n) (C n) ω :=
    clampedScreeningInitial_operator_eq hBc strength (ε n) (C n) (φ.sample (W n) (ε n))
      (φ.measurable_sample (W n) (ε n)) ω
  have hRaw' := rareOriginClampedNoisePotential_eq φ (W n) Bclip strength (ε n) (C n) ω (not_not.mp hω.2)
  rw [← hInitial.trans hRaw']
  exact hRayleigh n ω hω.1

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem physicalActivation_boundedZoom_contradiction
    {Ω : Type*} [MeasurableSpace Ω]
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε r r₀ C : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s))
    {strength ν m δ β A : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hm : 0 < m) (hδ : 0 < δ) (hβ : 0 < β) (hBudget : 6*δ < 1-Real.sqrt (1-ν))
    (hInit : ∀ᶠ n in atTop, ε n ≤ r₀ n ∧ (r₀ n)^2*|C n| ≤ A*coupling strength (ε n)^2)
    (N : ℕ → ℕ) (q : ∀ n, Fin (N n+1) → ScreeningRadius)
    (hRadius : ∀ n, (q n (Fin.last (N n))).radius = r n)
    (hWidth : ∀ n, (q n (Fin.last (N n))).width = 2*β*r n)
    (hDelta : ∀ n, (q n (Fin.last (N n))).delta = δ) :
    ∃ B₀ > 0, ∀ {Bclip : ℝ} (hBclip : B₀ ≤ Bclip) (hBc : 0 ≤ Bclip),
      let U (n : ℕ) := clampedScreeningInitial hBc strength (ε n) (C n)
        (φ.sample (W n) (ε n)) (φ.measurable_sample (W n) (ε n))
      (∀ a > ldBudget strength ν 0, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-(a*logCutoff (ε n)))) ≤
        let u := q n ∘ Fin.castSucc
        physicalScreeningProductLaw (P n) (logCutoff (ε n)) u
          {p | screeningEnergy m hm (q n (Fin.last (N n))) (physicalScreeningOnProduct m hm (U n) u) p 0 < 5*δ}) →
      False := by
  let cost := ldBudget strength ν 0
  have hVar : varianceFlow strength 0 = strength^2 := by rw [varianceFlow,mul_zero,sub_zero,div_one]
  have hν' := sub_nonneg.mpr hν₁
  have hCost : 0 ≤ cost := by
    dsimp [cost,ldBudget]
    rw [hVar]
    unfold sobolevSq
    positivity
  obtain ⟨B₀,hB₀,hClip⟩ := rareOrigin_truncation_error_family φ P W ε hε₀ hLog hstrength
    (show 0 < cost+1 by positivity)
  refine ⟨B₀,hB₀,?_⟩
  intro Bclip hBclip hBc U hCostLower
  have hRaw : ∀ᶠ n in atTop, P n {ω | clampedPotential Bclip strength (ε n) (φ.sample (W n) (ε n) ω) ≠
      rawPotential strength (ε n) (φ.sample (W n) (ε n) ω)} ≤
        ENNReal.ofReal (Real.exp (-(ldBudget strength ν 0+1)*logCutoff (ε n))) := by
    refine hClip.mono fun n hn ↦ (measure_mono ?_).trans hn
    intro ω hω
    by_contra hn'
    have h₀ : clampedPotential B₀ strength (ε n) (φ.sample (W n) (ε n) ω) =
        rawPotential strength (ε n) (φ.sample (W n) (ε n) ω) := not_not.mp hn'
    have hPoint := (clampedPotential_eq_iff hB₀.le (φ.sample (W n) (ε n) ω)).mp h₀
    exact hω ((clampedPotential_eq_iff hBc (φ.sample (W n) (ε n) ω)).mpr
      fun z ↦ (hPoint z).trans (div_le_div_of_nonneg_right hBclip (sq_nonneg _)))
  have hCounterterm := tendsto_rareOrigin_counterterm_of_initial_budget ε r r₀ C hε₀ hε₁ hr₀
    hLog hs hScale strength hInit
  exact physicalActivation_boundedZoom_contradiction_of_clippingTail hTalenti φ P W ε r C
    hε₀ hε₁ hr₀ hr₁ hLog hs hScale hstrength hcrit hν hν₁ hm hδ hβ hBudget hCounterterm N q
    hRadius hWidth hDelta hBc hRaw hCostLower

end FixedMass
