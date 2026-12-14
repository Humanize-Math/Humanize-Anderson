import FixedMass.PhysicalTerminalCanonicalMovingHigher
import FixedMass.PhysicalTerminalCanonicalDiagonalHigher
import FixedMass.PhysicalTerminalCanonicalMoments
import FixedMass.PhysicalTerminalCanonicalGap
import FixedMass.PhysicalTerminalEventualCumulants

/-! The canonical terminal phase uses only its first two cumulant limits
as inputs. Integrability and the higher orders follow from the physical
terminal gap, geometry and rough estimates on the same marked supply. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalFirstSecond_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure EffectiveTestFirstSecond {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (effective : ι → Ω → ℝ) (variance : ℝ) : Prop where
  first : Tendsto (fun i ↦ realTestedCumulant P (effective i) 1) l (𝓝 0)
  second : Tendsto (fun i ↦ realTestedCumulant P (effective i) 2) l (𝓝 variance)

def EffectiveTestFirstSecond.withEventualMoments {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {effective : ι → Ω → ℝ} {variance : ℝ}
    (h : EffectiveTestFirstSecond P l effective variance)
    (hMom : ∀ᶠ i in l, ∀ k : ℕ, Integrable (fun p ↦ effective i p ^ k) P)
    (hHigher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (effective i) k) l (𝓝 0)) :
    EffectiveTestEventualCumulantLimits P l effective variance :=
  ⟨hMom,h.first,h.second,hHigher⟩

def canonicalTerminalDiagonalFirstSecond
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {m strength : ℝ} (hm : 0 < m) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (data : TerminalOperatorInput (P : Measure Ω) cutoffFilter m hm) (f : UnitTorusRapidCoefficientSpace) : Prop :=
  let probe := unitTorusRapidPhysicalProbe m hm f
  let F : Fin 1 → UnitTorusL2 := fun _ ↦ probe.test
  let off := diagonalTerminalOffset (p := P) (strength := strength) hm W f
  EffectiveTestFirstSecond (P : Measure Ω) cutoffFilter
    (data.effectiveObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) 0 probe.greenTest)

def canonicalTerminalMixedFirstSecond
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (data : TerminalOperatorInput (P : Measure Ω) cutoffFilter m hm)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) : Prop :=
  let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
  let F := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
  let off := mixedTerminalOffset (p := P) (strength := strength) hm φ W W' hind t
  EffectiveTestFirstSecond (P : Measure Ω) cutoffFilter
    (data.effectiveObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t))

set_option maxHeartbeats 2600000 in
def canonicalTerminalPhaseContinuation_of_physical_first_second
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε*φ.radius ≤ A*terminalPhysicalRadius ε)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hTail : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw (P : Measure Ω) L (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z^2))))
    (rough : CanonicalTerminalRoughInput ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) m hm strength)
    (hU : ∀ᶠ ε in cutoffFilter, ∀ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)),
      rough.operator.U ε p = (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator
          (p.1,p.2 ε)) :
    let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
    let V := W.pullback π
    let V' := W'.pullback π
    let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
      fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
    (∀ f : UnitTorusRapidCoefficientSpace, Tendsto
      (fun ε ↦ canonicalOriginalDiagonalComplexPhase Q V φ m hm strength counterterm f ε -
        rough.operator.nonrealPhase (coupling strength) Finset.univ (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
          (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) cutoffFilter (𝓝 0)) →
    (∀ {n : ℕ} (t : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ t i) → Tendsto
      (fun ε ↦ canonicalOriginalComplexPhase Q V V' hV φ m hm strength counterterm t ε -
        rough.operator.nonrealPhase (coupling strength) Finset.univ
          (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
          (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) cutoffFilter (𝓝 0)) →
    (∀ f, canonicalTerminalDiagonalFirstSecond (P := Q) (strength := strength) hm V rough.operator f) →
    (∀ {n : ℕ} (t : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ t i) →
      canonicalTerminalMixedFirstSecond (P := Q) (strength := strength) hm φ V V' hV rough.operator t) →
    CanonicalPhaseContinuationInputs (p := Q) (strength := strength) hm φ V V' hV counterterm := by
  intro π Q V V' hV hCD hCM hD hM
  let Sample := Ω × (∀ i, Fin (n i) → UnitTorusCandidate)
  let μQ : Measure Sample :=
    (P : Measure Ω).prod (screeningSupply terminalLogScale q)
  letI : IsProbabilityMeasure μQ := inferInstanceAs
    (IsProbabilityMeasure ((P : Measure Ω).prod (screeningSupply terminalLogScale q)))
  let wQ : WhiteNoiseLaw (volume : Measure UnitTorus) μQ := V
  have hPhysicalGap := rough.eventually_gap_of_operator_identity P hm hBclamp φ W n q counterterm hU hGap
  have hMom {J : Type} (s : Finset J) (F : J → UnitTorusL2) (ℓ : RealTorusL2) (b : ℝ → ℝ) :
      ∀ᶠ ε in cutoffFilter, ∀ k : ℕ, Integrable (fun p₀ : Sample ↦
        rough.operator.effectiveObservation (coupling strength) s F (fun i p ↦ wQ.evaluate ℓ p+b i) ε p₀ ^ k) μQ := by
    filter_upwards [hPhysicalGap] with ε hε
    intro k
    exact TerminalOperatorInput.integrable_effectiveObservation_pow_of_gap (P := μQ) (l := cutoffFilter)
      (hm := hm) hδ rough.operator (coupling strength) s F wQ ℓ b ε hε.1 hε.2 k
  constructor
  · intro f
    let probe := unitTorusRapidPhysicalProbe m hm f
    let F : Fin 1 → UnitTorusL2 := fun _ ↦ probe.test
    let b ε := originalResolventCentering m hm strength ε (Finset.univ : Finset (Fin 1))
      (fun _ ↦ 1) F
    let off := diagonalTerminalOffset (p := Q) (strength := strength) hm V f
    have hL : EffectiveTestFirstSecond (Q : Measure _) cutoffFilter
        (rough.operator.effectiveObservation (coupling strength) Finset.univ F off)
        (jointVariance (beta strength) 0 probe.greenTest) := hD f
    have hOff : off = fun i p ↦ wQ.evaluate 0 p+b i := rfl
    have hI : ∀ᶠ ε in cutoffFilter, ∀ k : ℕ, Integrable (fun p₀ : Sample ↦
        rough.operator.effectiveObservation (coupling strength) Finset.univ F off ε p₀ ^ k) μQ := by
      rw [hOff]
      exact hMom Finset.univ F 0 b
    let hTest := hL.withEventualMoments hI (fun k hk ↦
      tendsto_canonicalTerminalDiagonalEffective_higher P hm hδ hα hα₁ hA hc hstrength
        hBclamp hk₀ k hk φ W n q counterterm hReach hGap hTail rough hU f)
    exact rough.continuationOfEventualCumulants (P := (Q : Measure _)) hstrength Finset.univ F off
      (fun _ ↦ (V.measurable_evaluate 0).add measurable_const)
      (fun _ ↦ ⟨unitTorusNativeRapidTest f,unitTorusNativeRapidTest_toL2 f,unitTorusNativeRapidTest_smooth f⟩)
      (hCD f) hTest
  · dsimp only
    intro n₀ t ht
    let M := unitTorusCanonicalLawData Q m hm strength φ V V' hV
    let F := weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t
    let b ε := originalResolventCentering m hm strength ε Finset.univ t (fun j ↦ (M.probe j).test)
    let off := mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t
    have hL : EffectiveTestFirstSecond (Q : Measure _) cutoffFilter
        (rough.operator.effectiveObservation (coupling strength) Finset.univ F off)
        (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t)) := hM t ht
    have hOff : off = fun i p ↦ wQ.evaluate (M.noiseDirection t) p+b i := rfl
    have hI : ∀ᶠ ε in cutoffFilter, ∀ k : ℕ, Integrable (fun p₀ : Sample ↦
        rough.operator.effectiveObservation (coupling strength) Finset.univ F off ε p₀ ^ k) μQ := by
      rw [hOff]
      exact hMom Finset.univ F (M.noiseDirection t) b
    let hTest := hL.withEventualMoments hI (fun k hk ↦
      tendsto_canonicalTerminalMixedEffective_higher P hm hδ hα hα₁ hA hc hstrength
        hBclamp hk₀ k hk φ W W' hind n q counterterm hReach hGap hTail rough hU t ht)
    exact rough.continuationOfEventualCumulants (P := (Q : Measure _)) hstrength Finset.univ F off
      (fun _ ↦ (V.measurable_evaluate (M.noiseDirection t)).add measurable_const)
      (weightedTerminalTest_has_native_source (p := Q) (strength := strength) hm φ V V' hV t)
      (hCM t ht) hTest

end
end FixedMass
