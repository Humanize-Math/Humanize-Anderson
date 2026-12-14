import FixedMass.PhysicalTerminalMovingMixedSmoothCumulants
import FixedMass.PhysicalCoupledPoissonCanonicalLawPullback

/-! The physical moving low-mode estimates give the higher effective
cumulants of the literal canonical terminal phase. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalMovingHigher_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem tendsto_canonicalTerminalMixedEffective_higher
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀) (k : ℕ) (hk : 3 ≤ k)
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
          (p.1,p.2 ε))
    {n₀ : ℕ} (t : EuclideanSpace ℝ (Fin n₀)) (ht : ∀ j, 0 ≤ t j) :
    let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
    let V := W.pullback π
    let V' := W'.pullback π
    let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
      fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
    Tendsto (fun ε ↦ realTestedCumulant (Q : Measure _)
      (rough.operator.effectiveObservation (coupling strength) Finset.univ
        (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
        (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) k) cutoffFilter (𝓝 0) := by
  intro π Q V V' hV
  let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
  let f := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
  choose F hF hsmooth using fun j : Fin n₀ ↦ weightedTerminalTest_has_native_source (p := P) (strength := strength) hm φ W W' hind t j
  have h := tendsto_physical_terminal_native_mixedLowPairing_higherCumulant hm hδ hα hα₁ hA hc hstrength
    hBclamp hk₀ k hk φ W n q counterterm hReach hGap hTail F hsmooth t
  refine h.congr' ?_
  filter_upwards [rough.time,terminalLogScale_eventually_eq,hU] with ε hTime hLε hUε
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  let D := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
  let u (j : Fin n₀) := bareGreen m hm (terminalLowProjection (r^2) (f j))
  let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
  let Y (p : Ω × (Fin (n ε) → UnitTorusCandidate)) :=
    (∑ j, ((coupling strength ε : ℂ)⁻¹ * ⟪u j,D 0 p (u j)⟫_ℂ).re) + W.evaluate (M.noiseDirection t) p.1
  have hMeasY : Measurable Y := (Finset.measurable_sum _ fun j _ ↦ Complex.continuous_re.measurable.comp
    ((measurable_kernelPair
      (fun v ↦ measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hBclamp
        strength ε (counterterm ε) (q ε) 0 v) (u j) (u j)).const_mul _)).add
    ((W.measurable_evaluate (M.noiseDirection t)).comp measurable_fst)
  let pε (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)) := (p.1,p.2 ε)
  have hMP : MeasurePreserving pε (Q : Measure _) μ := by
    simpa only [hLε] using measurePreserving_screeningSupply_projection terminalLogScale q (P : Measure Ω) ε
  have hEq : rough.operator.effectiveObservation (coupling strength) Finset.univ
      (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
      (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε = Y ∘ pε := by
    funext p
    rw [canonicalTerminalMixed_effectiveObservation_eq (p := Q) (strength := strength) hm φ V V' hV
      rough.operator t ht ε p]
    have hτ : rough.operator.τ ε = r^2 := hTime.trans (congrArg (fun x ↦ (finalRadius x)^2) hLε.symm)
    have hLow (j : Fin n₀) : bareGreen m hm (terminalLowProjection (rough.operator.τ ε) (M.probe j).test) =
        bareGreen m hm (terminalLowProjection (r^2) (M.probe j).test) := by rw [hτ]
    have hCutEq {s t : ℝ} (h : s = t) (hs : 0 < s) (ht : 0 < t) :
        cutoffGreen m s hm hs = cutoffGreen m t hm ht := by
      subst t
      rfl
    have hCut := hCutEq hτ (rough.operator.τ_pos ε) (pow_pos hr 2)
    let v (j : Fin n₀) := bareGreen m hm (terminalLowProjection (r^2) (M.probe j).test)
    change (V.evaluate (M.noiseDirection t) p + (coupling strength ε)⁻¹ *
      ∑ i : Fin n₀, t i * (⟪bareGreen m hm (terminalLowProjection (rough.operator.τ ε) (M.probe i).test),
        effectivePotential (cutoffGreen m (rough.operator.τ ε) hm (rough.operator.τ_pos ε))
          (rough.operator.U ε p) (bareGreen m hm (terminalLowProjection (rough.operator.τ ε) (M.probe i).test))⟫_ℂ).re) =
      Y (pε p)
    simp only [hCut,hUε p,hLow]
    change W.evaluate (M.noiseDirection t) p.1 + (coupling strength ε)⁻¹ *
      (∑ i : Fin n₀, t i * (⟪v i,D 0 (pε p) (v i)⟫_ℂ).re) =
      (∑ j, ((coupling strength ε : ℂ)⁻¹ * ⟪u j,D 0 (pε p) (u j)⟫_ℂ).re) +
        W.evaluate (M.noiseDirection t) p.1
    rw [add_comm (W.evaluate (M.noiseDirection t) p.1)]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu : u j = ((Real.sqrt (t j) : ℝ) : ℂ) • v j := by
      simp only [u,f,weightedTerminalTest,map_smul,v,M]
    rw [hu,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    simp only [← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← mul_assoc (Real.sqrt (t j)) (Real.sqrt (t j)),Real.mul_self_sqrt (ht j)]
  change realTestedCumulant μ
      (fun p ↦ (∑ j, ((coupling strength ε : ℂ)⁻¹ *
        ⟪bareGreen m hm (terminalLowProjection (r^2) (torusInitialDataL2 (F j))),
        D 0 p (bareGreen m hm (terminalLowProjection (r^2) (torusInitialDataL2 (F j))))⟫_ℂ).re) +
        W.evaluate (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ (canonicalTerminalNoiseDirectionTest t)) p.1) k = _
  simp_rw [hF,canonicalTerminalNoiseDirectionTest_toLp P m hm strength φ W W' hind t]
  rw [hEq,realTestedCumulant_comp_measurePreserving hMP Y hMeasY]

end
end FixedMass
