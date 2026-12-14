import FixedMass.RareRayleighBoundedZoomContradiction
import FixedMass.PhysicalTruncation
import FixedMass.MicroscopicNoiseLawUniqueness

/-! Negligible truncation is removed from the actual bounded-zoom
rare event before applying the physical Rayleigh contradiction. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

theorem retain_rare_rate_on_diff {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {cost b : ℝ} (hb : cost < b) (A B : ℕ → Set Ω)
    (hA : ∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L n)) ≤ μ n (A n))
    (hB : ∀ᶠ n in atTop, μ n (B n) ≤ ENNReal.ofReal (Real.exp (-b*L n))) :
    ∀ a > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L n)) ≤ μ n (A n \ B n) := by
  intro a ha
  let c := (cost+min a b)/2
  have hmin : cost < min a b := lt_min ha hb
  have hc : cost < c := by dsimp [c]; linarith
  have hca : c < a := (show c < min a b by dsimp [c]; linarith).trans_le (min_le_left _ _)
  have hcb : c < b := (show c < min a b by dsimp [c]; linarith).trans_le (min_le_right _ _)
  have haL := (tendsto_atTop.1 hL) (Real.log 2/(a-c))
  have hbL := (tendsto_atTop.1 hL) (Real.log 2/(b-c))
  filter_upwards [hA c hc,hB,haL,hbL] with n hnA hnB hn₁ hn₂
  have hHalf (x : ℝ) (hx : c < x) (h : Real.log 2/(x-c) ≤ L n) :
      Real.exp (-x*L n) ≤ (1/2)*Real.exp (-c*L n) := by
    rw [one_div,← Real.exp_log (by norm_num : (0 : ℝ) < 2),← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
    nlinarith only [(div_le_iff₀ (sub_pos.mpr hx)).mp h]
  have hAdd : ENNReal.ofReal (Real.exp (-a*L n)) + ENNReal.ofReal (Real.exp (-b*L n)) ≤
      ENNReal.ofReal (Real.exp (-c*L n)) := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hHalf a hca hn₁,hHalf b hcb hn₂])
  have hμ : μ n (A n) ≤ μ n (A n \ B n)+μ n (B n) :=
    (measure_mono (subset_diff_union (A n) (B n))).trans (measure_union_le _ _)
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-c*L n))-ENNReal.ofReal (Real.exp (-b*L n)) :=
      ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hAdd
    _ ≤ μ n (A n)-μ n (B n) := tsub_le_tsub hnA hnB
    _ ≤ _ := tsub_le_iff_right.mpr hμ

private theorem measurable_rareOriginClippingBad (B strength ε : ℝ) (hB : 0 ≤ B) :
    MeasurableSet {ξ : C(UnitTorus, ℂ) | clampedPotential B strength ε ξ ≠ rawPotential strength ε ξ} := by
  have hSet : {ξ : C(UnitTorus, ℂ) | clampedPotential B strength ε ξ = rawPotential strength ε ξ} =
      ⋂ z : UnitTorus, {ξ : C(UnitTorus, ℂ) | |coupling strength ε*(ξ z).re| ≤ B/ε^2} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iInter,clampedPotential_eq_iff hB]
  have hClosed : IsClosed {ξ : C(UnitTorus, ℂ) |
      clampedPotential B strength ε ξ = rawPotential strength ε ξ} := by
    rw [hSet]
    refine isClosed_iInter fun z => isClosed_le ?_ continuous_const
    exact (continuous_const.mul (Complex.continuous_re.comp (continuous_eval_const z))).abs
  exact hClosed.measurableSet.compl

theorem rareOrigin_truncation_error_family {Ω : Type*} [MeasurableSpace Ω]
    (φ : UnitTorusMollifier) (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    {strength a : ℝ} (hstrength : 0 < strength) (ha : 0 < a) :
    ∃ B > 0, ∀ᶠ n in atTop, P n {ω | clampedPotential B strength (ε n) (φ.sample (W n) (ε n) ω) ≠
        rawPotential strength (ε n) (φ.sample (W n) (ε n) ω)} ≤
      ENNReal.ofReal (Real.exp (-a*logCutoff (ε n))) := by
  have hE : Tendsto ε atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hLog)).congr'
      (.of_forall fun n => ?_)
    change (Real.exp (Real.log (1/ε n)))⁻¹ = ε n
    rw [Real.exp_log (one_div_pos.mpr (hε₀ n)),one_div,inv_inv]
  have hE' : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hE,.of_forall hε₀⟩
  obtain ⟨B,hB,hTail⟩ := φ.truncation_error (W 0) hstrength ha
  refine ⟨B,hB,?_⟩
  filter_upwards [hE'.eventually hTail] with n hn
  let N := {ξ : C(UnitTorus, ℂ) | clampedPotential B strength (ε n) ξ ≠ rawPotential strength (ε n) ξ}
  have hN : MeasurableSet N := measurable_rareOriginClippingBad B strength (ε n) hB.le
  have hEq := φ.law_sample_eq_of_whiteNoiseLaw (W n) (W 0) (hε₀ n)
  have hh := congrArg (fun μ : Measure (C(UnitTorus, ℂ)) => μ N) hEq
  change (Measure.map (φ.sample (W n) (ε n)) (P n)) N =
    (Measure.map (φ.sample (W 0) (ε n)) (P 0)) N at hh
  rw [Measure.map_apply (φ.measurable_sample (W n) (ε n)) hN,
    Measure.map_apply (φ.measurable_sample (W 0) (ε n)) hN] at hh
  exact hh.trans_le hn

def rareOriginClampedNoisePotential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (B strength ε c : ℝ) (ω : Ω) : UnitTorusOperator :=
  torusMultiplication (clampedPotential B strength ε (φ.sample W ε ω)-ContinuousMap.const _ (c : ℂ))

theorem rareOriginClampedNoisePotential_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (B strength ε c : ℝ) (ω : Ω)
    (h : clampedPotential B strength ε (φ.sample W ε ω) = rawPotential strength ε (φ.sample W ε ω)) :
    rareOriginClampedNoisePotential φ W B strength ε c ω = rareOriginNoisePotential φ W strength ε c ω := by
  rw [rareOriginClampedNoisePotential,h,rareOriginNoisePotential]
  congr 1
  ext z
  change ((coupling strength ε*(φ.sample W ε ω z).re : ℝ) : ℂ)-(c : ℂ) =
    ((coupling strength ε*(φ.sample W ε ω z).re-c : ℝ) : ℂ)
  rw [Complex.ofReal_sub]

theorem rareRayleigh_boundedZoom_clipped_physical_contradiction
    {Ω : Type*} [MeasurableSpace Ω]
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε r r₀ c : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n => ε n/r n) atTop (𝓝 s))
    {strength ν m δ β C : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hm : 0 < m) (hBudget : 6*δ < 1-Real.sqrt (1-ν))
    (hInit : ∀ᶠ n in atTop, ε n ≤ r₀ n ∧ (r₀ n)^2*|c n| ≤ C*coupling strength (ε n)^2)
    (B : ℕ → Ω → UnitTorusOperator)
    (hB : ∀ n ω f, 0 ≤ (⟪f,B n ω f⟫_ℂ).re)
    (hBConj : ∀ n ω f, unitTorusL2Conjugation (B n ω f) = B n ω (unitTorusL2Conjugation f))
    (A : ℕ → Set Ω)
    (hA : ∀ a > ldBudget strength ν 0, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a*logCutoff (ε n))) ≤ P n (A n)) :
    ∃ B₀ > 0, ∀ Bclip ≥ B₀,
      (∀ n ω, ω ∈ A n →
        ∃ f : unitTorusRayleighTest (Metric.closedBall 0 (β*r n)),
          (r n)^2*graphScreenedEnergy m ((r n)^2) hm (sq_pos_of_pos (hr₀ n))
            (rareOriginClampedNoisePotential φ (W n) Bclip strength (ε n) (c n) ω-B n ω) f.1 ≤ 6*δ) →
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
  intro Bclip hBclip hLow
  let bad (n : ℕ) := {ω | clampedPotential Bclip strength (ε n) (φ.sample (W n) (ε n) ω) ≠
    rawPotential strength (ε n) (φ.sample (W n) (ε n) ω)}
  have hClip' : ∀ᶠ n in atTop, P n (bad n) ≤ ENNReal.ofReal (Real.exp (-(cost+1)*logCutoff (ε n))) := by
    refine hClip.mono fun n hn => (measure_mono ?_).trans hn
    intro ω hω
    by_contra hn'
    have h₀ : clampedPotential B₀ strength (ε n) (φ.sample (W n) (ε n) ω) =
        rawPotential strength (ε n) (φ.sample (W n) (ε n) ω) := not_not.mp hn'
    have hPoint := (clampedPotential_eq_iff hB₀.le (φ.sample (W n) (ε n) ω)).mp h₀
    exact hω ((clampedPotential_eq_iff (hB₀.le.trans hBclip) (φ.sample (W n) (ε n) ω)).mpr
      fun z => (hPoint z).trans (div_le_div_of_nonneg_right hBclip (sq_nonneg _)))
  let A' (n : ℕ) := A n \ bad n
  have hA' := retain_rare_rate_on_diff P (fun n => logCutoff (ε n)) hLog
    (lt_add_one cost) A bad hA hClip'
  have hc := tendsto_rareOrigin_counterterm_of_initial_budget ε r r₀ c hε₀ hε₁ hr₀
    hLog hs hScale strength hInit
  refine rareRayleigh_boundedZoom_physical_contradiction (β := β) hTalenti φ P W ε r c hε₀ hε₁ hr₀ hr₁ hLog
    hs hScale hc hstrength hcrit hν hν₁ hm hBudget B hB hBConj A' hA' ?_
  intro n ω hω
  have hEq := rareOriginClampedNoisePotential_eq φ (W n) Bclip strength (ε n) (c n) ω (not_not.mp hω.2)
  simpa only [hEq] using hLow n ω hω.1

end FixedMass
