import FixedMass.PhysicalActivationBoundedZoom

/-! Bounded microscopic ratio in the activation step of §8. The
clipping threshold is fixed before the choice of a failure sequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedBoundedContinuationUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_boundedZoom_no_failure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength ν m δ : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) (hm : 0 < m) (hδ : 0 < δ)
    (hBudget : 6*δ < 1-Real.sqrt (1-ν)) :
    ∃ B₀ > 0, ∀ {Bclip : ℝ} (hBclip : B₀ ≤ Bclip) (hBc : 0 ≤ Bclip)
      (ε r C : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
      (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
      (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
      {c s β A : ℝ} (hc : 0 < c) (hs : 0 < s) (hβ : 0 < β)
      (hScale : Tendsto (fun n => ε n/r n) atTop (𝓝 s))
      (hInit : ∀ᶠ n in atTop, (c*ε n)^2*|C n| ≤ A*coupling strength (ε n)^2)
      (N : ℕ → ℕ) (q : ∀ n, Fin (N n+1) → ScreeningRadius)
      (hRadius : ∀ n, (q n (Fin.last (N n))).radius = r n)
      (hWidth : ∀ n, (q n (Fin.last (N n))).width = 2*β*r n)
      (hDelta : ∀ n, (q n (Fin.last (N n))).delta = δ),
      let U n := clampedScreeningInitial hBc strength (ε n) (C n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      (∀ᶠ n in atTop, (1/2)*Real.exp (-(ldBudget strength ν (scaleFraction (ε n) c (r n)) *
          logCutoff (ε n))) ≤ physicalContinuationActivationProbability P (logCutoff (ε n)) m hm (U n) (q n)) →
      False := by
  let cost := ldBudget strength ν 0
  have hVar : varianceFlow strength 0 = strength^2 := by rw [varianceFlow,mul_zero,sub_zero,div_one]
  have hν' := sub_nonneg.mpr hν₁
  have hCost : 0 ≤ cost := by
    dsimp [cost,ldBudget]
    rw [hVar]
    unfold sobolevSq
    positivity
  obtain ⟨B₀,hB₀,hClip⟩ := φ.truncation_error W hstrength (show 0 < cost+1 by positivity)
  refine ⟨B₀,hB₀,?_⟩
  intro Bclip hBclip hBc ε r C hε₀ hε₁ hr₀ hr₁ hLog c s β A hc hs hβ hScale hInit N q
    hRadius hWidth hDelta U hFail
  have hE : Tendsto ε atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hLog)).congr fun n => ?_
    change (Real.exp (Real.log (1/ε n)))⁻¹ = ε n
    rw [Real.exp_log (one_div_pos.mpr (hε₀ n)),one_div,inv_inv]
  have hE' : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hE,.of_forall hε₀⟩
  have hRaw : ∀ᶠ n in atTop, P {ω | clampedPotential Bclip strength (ε n) (φ.sample W (ε n) ω) ≠
      rawPotential strength (ε n) (φ.sample W (ε n) ω)} ≤
        ENNReal.ofReal (Real.exp (-(cost+1)*logCutoff (ε n))) := by
    refine (hE'.eventually hClip).mono fun n hn => (measure_mono ?_).trans hn
    intro ω hω
    by_contra hn'
    have h₀ : clampedPotential B₀ strength (ε n) (φ.sample W (ε n) ω) =
        rawPotential strength (ε n) (φ.sample W (ε n) ω) := not_not.mp hn'
    have hPoint := (clampedPotential_eq_iff hB₀.le (φ.sample W (ε n) ω)).mp h₀
    exact hω ((clampedPotential_eq_iff hBc (φ.sample W (ε n) ω)).mpr
      fun z => (hPoint z).trans (div_le_div_of_nonneg_right hBclip (sq_nonneg _)))
  let ell (n : ℕ) := logCutoff (ε n)
  let t (n : ℕ) := scaleFraction (ε n) c (r n)
  let u (n : ℕ) := q n ∘ Fin.castSucc
  let Q (n : ℕ) := q n (Fin.last (N n))
  let M (n : ℕ) := physicalScreeningProductLaw P (ell n) (u n)
  let E (n : ℕ) := {p | screeningEnergy m hm (Q n) (physicalScreeningOnProduct m hm (U n) (u n)) p 0 <
    5*(Q n).delta}
  letI (n : ℕ) : IsProbabilityMeasure (M n) := inferInstanceAs
    (IsProbabilityMeasure (physicalScreeningProductLaw P (ell n) (u n)))
  have ht := tendsto_scaleFraction_zero_of_positive_microscopic_ratio ε r hε₀ hr₀
    hc hs hLog hScale
  have ht₁ : ∀ᶠ n in atTop, t n ≤ 1 := .of_forall fun _ => min_le_left _ _
  have hRate := rareActivation_exponential_rate_of_failure M hstrength hcrit zero_le_one ell t hLog ht ht₁ E hFail
  have hCounterterm := tendsto_rareOrigin_counterterm_of_initial_budget ε r ε C hε₀ hε₁ hr₀
    hLog hs hScale strength (C := A/c^2) (hInit.mono fun n hn => ⟨le_rfl,by
      calc
        _ = ((c*ε n)^2*|C n|)/c^2 := by field_simp [hc.ne']; ring
        _ ≤ _ := (div_le_div_of_nonneg_right hn (sq_nonneg _)).trans_eq (by ring)⟩)
  refine physicalActivation_boundedZoom_contradiction_of_clippingTail hTalenti φ (fun _ => P) (fun _ => W)
    ε r C hε₀ hε₁ hr₀ hr₁ hLog hs hScale hstrength hcrit hν hν₁ hm hδ hβ
    hBudget hCounterterm N q hRadius hWidth hDelta hBc hRaw ?_
  intro a ha
  exact (hRate a ha).mono fun n hn => by
    change ENNReal.ofReal (Real.exp (-(a*ell n))) ≤ M n
      {p | screeningEnergy m hm (Q n) (physicalScreeningOnProduct m hm (U n) (u n)) p 0 < 5*δ}
    rw [← hDelta n]
    exact hn

end FixedMass
