import FixedMass.PhysicalMarkedResponseErrorRate
import FixedMass.PhysicalMarkedMixedClockAtRadius
import FixedMass.RareMarkedFullScheduleGram

/-! Read the marked RG estimates at the actual pre-activation observation
clocks and on the same valid prefix laws as the weak Gram limit. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareMarkedPrefixResponseLimits_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem tendsto_rareIteratedLimit_of_positive_fixed_limits {X : Type*} [MetricSpace X]
    {a : ℕ × ℕ → X} {b : X}
    (hInner : ∀ j > 0, Tendsto (fun n ↦ a (j,n)) atTop (𝓝 b)) :
    Tendsto a rareIteratedLimit (𝓝 b) := by
  let a' (p : ℕ × ℕ) := if p.1=0 then b else a p
  have h : Tendsto a' rareIteratedLimit (𝓝 b) :=
    tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ => b) (fun j => by
      by_cases hj : j=0
      · simpa only [a',if_pos hj] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b))
      · simpa only [a',if_neg hj] using hInner j (Nat.pos_of_ne_zero hj)) tendsto_const_nhds
  apply h.congr'
  apply Filter.eventually_curry_iff.mpr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  exact .of_forall fun n => if_neg hj.ne'

private theorem tendsto_markedPrefix_reference {I : Type*} {l : Filter I} {strength tlim : ℝ}
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (htlim : tlim ≤ 1)
    (ε stop : I → ℝ) (hL : Tendsto (logCutoff ∘ ε) l atTop)
    (hStop : Tendsto (fun i => stop i/logCutoff (ε i)) l (𝓝 tlim)) :
    Tendsto (fun i => (1-rgCoefficient*(coupling strength (ε i))^2*stop i)^(-(1/4:ℝ)))
      l (𝓝 (responseFlow strength tlim)) := by
  have hDen : 1-rgCoefficient*strength^2*tlim = flowDenominator strength tlim := by
    rw [rgCoefficient_eq,flowDenominator]
    ring
  have hPositive : 0 < 1-rgCoefficient*strength^2*tlim := by
    rw [hDen]
    exact flowDenominator_pos hStrength hCrit htlim
  have hD : Tendsto (fun i => 1-rgCoefficient*strength^2*(stop i/logCutoff (ε i))) l
      (𝓝 (1-rgCoefficient*strength^2*tlim)) := (hStop.const_mul _).const_sub _
  have hC : ContinuousAt (fun z : ℝ => z^(-(1/4:ℝ))) (1-rgCoefficient*strength^2*tlim) :=
    continuousAt_id.rpow_const (Or.inl hPositive.ne')
  have h : Tendsto (fun i => (1-rgCoefficient*strength^2*(stop i/logCutoff (ε i)))^(-(1/4:ℝ)))
      l (𝓝 (responseFlow strength tlim)) := by
    rw [responseFlow,← hDen]
    have hExp : -(1/4:ℝ) = (-1/4:ℝ) := by norm_num
    simpa only [hExp,Function.comp_apply] using hC.tendsto.comp hD
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop (0:ℝ)] with i hi
  change 0 < logCutoff (ε i) at hi
  have hEq : (coupling strength (ε i))^2 = strength^2/logCutoff (ε i) := by
    simp only [coupling,div_pow,Real.sq_sqrt hi.le]
  rw [hEq]
  congr 1
  ring

private theorem physicalMarked_projected_at_clock {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m α r₀ s τ : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hr₀ : 0 < r₀) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω) (h : τ = cutoffTime r₀ s) :
    scaledCumulantNorm 0 (Real.sqrt τ) (removeCumulantDiagonal (α*τ)
      (physicalRelativeCumulant μ (mul_pos hα hτ)
        (fun _ : Fin 1 => effectiveMarked (cutoffGreen m τ hm hτ) ∘ U.operator) physicalMeanEndpointOrder)) =
    scaledCumulantNorm 0 (r₀*Real.exp s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
      (physicalRelativeCumulant μ (mul_pos hα (cutoffTime_pos hr₀ s))
        (fun _ : Fin 1 => effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ U.operator) physicalMeanEndpointOrder)) := by
  let t := cutoffTime r₀ s
  have ht : 0 < t := cutoffTime_pos hr₀ s
  let F (a : {x : ℝ // 0 < x}) :=
    scaledCumulantNorm 0 (Real.sqrt a.1) (removeCumulantDiagonal (α*a.1)
      (physicalRelativeCumulant μ (mul_pos hα a.2)
        (fun _ : Fin 1 => effectiveMarked (cutoffGreen m a.1 hm a.2) ∘ U.operator) physicalMeanEndpointOrder))
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m t hm ht := cutoffGreenPath_of_pos hm ht
  have hRad : Real.sqrt t = r₀*Real.exp s := by
    change Real.sqrt (cutoffTime r₀ s) = _
    rw [cutoffTime_eq_logRadius_sq]
    exact Real.sqrt_sq (mul_pos hr₀ (Real.exp_pos _)).le
  calc
    _ = F ⟨t,ht⟩ :=
      congrArg F (Subtype.ext h : (⟨τ,hτ⟩ : {x : ℝ // 0 < x}) = ⟨t,ht⟩)
    _ = _ := by
      dsimp only [F]
      rw [hRad,hK]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 3500 in
theorem tendsto_physicalMarked_prefix_scalar_and_projected_of_rate_with_error_radius
    {Ω : ℕ → ℕ → Type} [∀ j n, MeasurableSpace (Ω j n)] (ν : ∀ j n, Measure (Ω j n))
    [∀ j n, IsProbabilityMeasure (ν j n)]
    {m α c strength tlim : ℝ} (hm : 0 < m) (hα : 0 < α) (hc : 0 < c)
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (htlim : tlim ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hL : Tendsto (logCutoff ∘ ε) atTop atTop)
    (τ stop errorRadius : ℕ → ℕ → ℝ) (hτ₀ : ∀ j n, 0 < τ j n)
    (U : ∀ j n, ScreeningPotentialSection (Ω j n))
    (Cf CY : ℕ → ℝ) (p : ℕ) :
    let r₀ (n : ℕ) := c*ε n
    let L (n : ℕ) := logCutoff (ε n)
    let R (j n : ℕ) := r₀ n*Real.exp (stop j n)
    let htime (j n : ℕ) := cutoffTime_pos (mul_pos hc (hε n)) (stop j n)
    let J (j n : ℕ) := effectiveMarked (cutoffGreenLog m hm (r₀ n) (stop j n)) ∘ (U j n).operator
    let Jτ (j n : ℕ) := effectiveMarked (cutoffGreen m (τ j n) hm (hτ₀ j n)) ∘ (U j n).operator
    let mass (j n : ℕ) := physicalMarkedClockMass (ν j n) (r₀ := r₀ n) hm (U j n).operator (stop j n)
    let e := torusOperatorMode 1 (0:Grid 4)
    (∀ j > 0, ∀ᶠ n in atTop, τ j n = cutoffTime (r₀ n) (stop j n)) →
    (∀ j > 0, Tendsto (errorRadius j) atTop (𝓝 0)) →
    (∀ j > 0, Tendsto (fun n => stop j n/L n) atTop (𝓝 tlim)) →
    (∀ j > 0, ∀ᶠ n in atTop,
      ‖mass j n-((1-rgCoefficient*(coupling strength (ε n))^2*stop j n)^(-(1/4:ℝ)):ℝ)‖ ≤
        Cf j*markedResponseErrorRate strength (4*p) (L n) (errorRadius j n)) →
    (∀ j > 0, ∀ᶠ n in atTop, scaledCumulantNorm 0 (R j n)
      (removeCumulantDiagonal (α*cutoffTime (r₀ n) (stop j n))
        (physicalRelativeCumulant (ν j n) (mul_pos hα (htime j n))
          (fun _ : Fin 1 => J j n) physicalMeanEndpointOrder)) ≤
        CY j*(1+Real.log (L n))^(2*p)*(coupling strength (ε n))^2) →
    Tendsto (fun v : ℕ × ℕ => (∫ ω,kernelPair (Jτ v.1 v.2 ω) e e ∂ν v.1 v.2).re)
      rareIteratedLimit (𝓝 (responseFlow strength tlim)) ∧
    Tendsto (fun v : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (τ v.1 v.2))
      (removeCumulantDiagonal (α*τ v.1 v.2)
        (physicalRelativeCumulant (ν v.1 v.2) (mul_pos hα (hτ₀ v.1 v.2))
          (fun _ : Fin 1 => Jτ v.1 v.2) physicalMeanEndpointOrder)))
      rareIteratedLimit (𝓝 0) := by
  intro r₀ L R htime J Jτ mass e hGeometry hErrorRadius hClock hScalar hProj
  have hHeat (j n : ℕ) (h : τ j n = cutoffTime (r₀ n) (stop j n)) :
      cutoffGreenLog m hm (r₀ n) (stop j n) = cutoffGreen m (τ j n) hm (hτ₀ j n) := by
    have hEq := congrArg (fun t : {x : ℝ // 0 < x} => cutoffGreen m t.1 hm t.2)
      (Subtype.ext h : (⟨τ j n,hτ₀ j n⟩ : {x : ℝ // 0 < x}) =
        ⟨cutoffTime (r₀ n) (stop j n),htime j n⟩)
    exact (show cutoffGreenLog m hm (r₀ n) (stop j n) =
      cutoffGreen m (cutoffTime (r₀ n) (stop j n)) hm (htime j n) from
      cutoffGreenPath_of_pos hm (htime j n)).trans hEq.symm
  constructor
  · apply tendsto_rareIteratedLimit_of_positive_fixed_limits
    intro j hj
    let ref (n : ℕ) := (1-rgCoefficient*(coupling strength (ε n))^2*stop j n)^(-(1/4:ℝ))
    have hRef : Tendsto ref atTop (𝓝 (responseFlow strength tlim)) :=
      tendsto_markedPrefix_reference hStrength hCrit htlim ε (stop j) hL (hClock j hj)
    have hError := tendsto_markedResponse_reference_error_of_rate strength (4*p)
      L (errorRadius j) hL (hErrorRadius j hj) (Cf j) (mass j) (fun n => (ref n:ℂ)) (hScalar j hj)
    have hRe : Tendsto (fun n => (mass j n).re-ref n) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.sub_re,Complex.ofReal_re,Complex.zero_re] using
        (Complex.continuous_re.tendsto (0:ℂ)).comp hError
    have hSum := hRe.add hRef
    rw [zero_add] at hSum
    refine hSum.congr' ?_
    filter_upwards [hGeometry j hj] with n hn
    have hEq : mass j n = ∫ ω,kernelPair (Jτ j n ω) e e ∂ν j n := by
      dsimp only [mass,physicalMarkedClockMass,Jτ,e,Function.comp_apply]
      rw [hHeat j n hn]
    rw [hEq]
    ring
  · apply tendsto_rareIteratedLimit_of_positive_fixed_limits
    intro j hj
    have hRate : Tendsto (fun n => CY j*(1+Real.log (L n))^(2*p)*(coupling strength (ε n))^2) atTop (𝓝 0) := by
      have h := ((tendsto_coarse_logPower_mul_rpow (2*p) (a := 1) (by norm_num)).comp hL).const_mul
        (CY j*strength^2)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hL.eventually_gt_atTop (0:ℝ)] with n hn
      change 0 < logCutoff (ε n) at hn
      change (CY j*strength^2)*((1+Real.log (L n))^(2*p)*(L n)^(-1:ℝ)) = _
      have hCoup : (coupling strength (ε n))^2 = strength^2/L n := by
        simp only [L,coupling,div_pow,Real.sq_sqrt hn.le]
      rw [hCoup,Real.rpow_neg_one,div_eq_mul_inv]
      ring
    apply squeeze_zero' (.of_forall fun n => scaledCumulantNorm_nonneg (Real.sqrt_pos.mpr (hτ₀ j n)) _ _) _ hRate
    filter_upwards [hGeometry j hj,hProj j hj] with n h hn
    exact (physicalMarked_projected_at_clock (ν j n) hm hα (mul_pos hc (hε n)) (hτ₀ j n)
      (U j n) h).le.trans hn

set_option maxHeartbeats 3200000 in
theorem tendsto_physicalMarked_prefix_scalar_and_projected_of_rate
    {Ω : ℕ → ℕ → Type} [∀ j n, MeasurableSpace (Ω j n)] (ν : ∀ j n, Measure (Ω j n))
    [∀ j n, IsProbabilityMeasure (ν j n)]
    {m α c strength tlim : ℝ} (hm : 0 < m) (hα : 0 < α) (hc : 0 < c)
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (htlim : tlim ≤ 1)
    (ε Rfinal : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hL : Tendsto (logCutoff ∘ ε) atTop atTop)
    (hRfinal : Tendsto Rfinal atTop (𝓝 0))
    (τ stop : ℕ → ℕ → ℝ) (hτ₀ : ∀ j n, 0 < τ j n)
    (U : ∀ j n, ScreeningPotentialSection (Ω j n))
    (Cf CY : ℕ → ℝ) (p : ℕ) :
    let r₀ (n : ℕ) := c*ε n
    let L (n : ℕ) := logCutoff (ε n)
    let R (j n : ℕ) := r₀ n*Real.exp (stop j n)
    let htime (j n : ℕ) := cutoffTime_pos (mul_pos hc (hε n)) (stop j n)
    let J (j n : ℕ) := effectiveMarked (cutoffGreenLog m hm (r₀ n) (stop j n)) ∘ (U j n).operator
    let Jτ (j n : ℕ) := effectiveMarked (cutoffGreen m (τ j n) hm (hτ₀ j n)) ∘ (U j n).operator
    let mass (j n : ℕ) := physicalMarkedClockMass (ν j n) (r₀ := r₀ n) hm (U j n).operator (stop j n)
    let e := torusOperatorMode 1 (0:Grid 4)
    (∀ j > 0, ∀ᶠ n in atTop, τ j n = cutoffTime (r₀ n) (stop j n) ∧ R j n ≤ Rfinal n) →
    (∀ j > 0, Tendsto (fun n => stop j n/L n) atTop (𝓝 tlim)) →
    (∀ j > 0, ∀ᶠ n in atTop,
      ‖mass j n-((1-rgCoefficient*(coupling strength (ε n))^2*stop j n)^(-(1/4:ℝ)):ℝ)‖ ≤
        Cf j*markedResponseErrorRate strength (4*p) (L n) (R j n)) →
    (∀ j > 0, ∀ᶠ n in atTop, scaledCumulantNorm 0 (R j n)
      (removeCumulantDiagonal (α*cutoffTime (r₀ n) (stop j n))
        (physicalRelativeCumulant (ν j n) (mul_pos hα (htime j n))
          (fun _ : Fin 1 => J j n) physicalMeanEndpointOrder)) ≤
        CY j*(1+Real.log (L n))^(2*p)*(coupling strength (ε n))^2) →
    Tendsto (fun v : ℕ × ℕ => (∫ ω,kernelPair (Jτ v.1 v.2 ω) e e ∂ν v.1 v.2).re)
      rareIteratedLimit (𝓝 (responseFlow strength tlim)) ∧
    Tendsto (fun v : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (τ v.1 v.2))
      (removeCumulantDiagonal (α*τ v.1 v.2)
        (physicalRelativeCumulant (ν v.1 v.2) (mul_pos hα (hτ₀ v.1 v.2))
          (fun _ : Fin 1 => Jτ v.1 v.2) physicalMeanEndpointOrder)))
      rareIteratedLimit (𝓝 0) := by
  intro r₀ L R htime J Jτ mass e hGeometry hClock hScalar hProj
  have hRadius (j : ℕ) (hj : 0 < j) : Tendsto (R j) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n => (mul_pos (mul_pos hc (hε n)) (Real.exp_pos (stop j n))).le)
      ((hGeometry j hj).mono fun _ h => h.2) hRfinal
  exact tendsto_physicalMarked_prefix_scalar_and_projected_of_rate_with_error_radius
    ν hm hα hc hStrength hCrit htlim ε hε hL τ stop R hτ₀ U Cf CY p
    (fun j hj => (hGeometry j hj).mono fun _ h => h.1) hRadius hClock hScalar hProj

end FixedMass
