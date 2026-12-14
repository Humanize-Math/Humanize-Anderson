import FixedMass.PhysicalTerminalCanonicalNoiseModes
import FixedMass.PhysicalTerminalMovingLowMean
import FixedMass.KernelVarianceIntegral
import FixedMass.PhysicalCoupledPoissonCanonicalLawPullback

/-! The scalar cumulants on the physical cutoff sample agree with the canonical
cumulants on the common marked supply. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalObservationTransport_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem tendsto_canonicalTerminalMixedEffective_of_physical
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m strength Bclamp : ℝ} (hm : 0 < m) (hBclamp : 0 ≤ Bclamp) (k : ℕ) (limit : ℝ)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (rough : CanonicalTerminalRoughInput ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) m hm strength)
    (hU : ∀ᶠ ε in cutoffFilter, ∀ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)),
      rough.operator.U ε p = (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator
          (p.1,p.2 ε))
    {n₀ : ℕ} (t : EuclideanSpace ℝ (Fin n₀)) (ht : ∀ j, 0 ≤ t j)
    (h : Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let D := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      let f := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
      let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
      let u j := bareGreen m hm (terminalLowProjection (r^2) (f j))
      realTestedCumulant (physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε))
        (fun p ↦ (∑ j, ((coupling strength ε : ℂ)⁻¹ * ⟪u j,D 0 p (u j)⟫_ℂ).re) + W.evaluate (M.noiseDirection t) p.1) k)
        cutoffFilter (𝓝 limit)) :
    let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
    let V := W.pullback π
    let V' := W'.pullback π
    let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
      fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
    Tendsto (fun ε ↦ realTestedCumulant (Q : Measure _)
      (rough.operator.effectiveObservation (coupling strength) Finset.univ
        (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
        (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) k) cutoffFilter (𝓝 limit) := by
  intro π Q V V' hV
  let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
  let f := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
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
  rw [hEq,realTestedCumulant_comp_measurePreserving hMP Y hMeasY]

set_option maxHeartbeats 2600000 in
theorem tendsto_canonicalTerminalDiagonalEffective_of_physical
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m strength Bclamp : ℝ} (hm : 0 < m) (hBclamp : 0 ≤ Bclamp) (k : ℕ) (limit : ℝ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (rough : CanonicalTerminalRoughInput ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) m hm strength)
    (hU : ∀ᶠ ε in cutoffFilter, ∀ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)),
      rough.operator.U ε p = (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator
          (p.1,p.2 ε)) (f : UnitTorusRapidCoefficientSpace)
    (h : Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let D := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      let u := bareGreen m hm (terminalLowProjection (r^2) (unitTorusRapidPhysicalProbe m hm f).test)
      realTestedCumulant (physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε))
        (fun p ↦ ((coupling strength ε : ℂ)⁻¹ * ⟪u,D 0 p u⟫_ℂ).re) k) cutoffFilter (𝓝 limit)) :
    let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
    let V := W.pullback π
    Tendsto (fun ε ↦ realTestedCumulant (Q : Measure _)
      (rough.operator.effectiveObservation (coupling strength) Finset.univ
        (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
        (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) k) cutoffFilter (𝓝 limit) := by
  intro π Q V
  have hNoise : V.evaluate 0 =ᵐ[(Q : Measure _)] fun _ ↦ 0 := by
    have h := (V.linearIsometry_coeFn 0).symm
    rw [map_zero] at h
    have hZ := Lp.coeFn_zero ℝ 2 ((P : Measure Ω).prod (screeningSupply terminalLogScale q))
    exact h.trans hZ
  refine h.congr' ?_
  filter_upwards [rough.time,terminalLogScale_eventually_eq,hU] with ε hTime hLε hUε
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  let D := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
  let u := bareGreen m hm (terminalLowProjection (r^2) (unitTorusRapidPhysicalProbe m hm f).test)
  let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
  let Y (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := ((coupling strength ε : ℂ)⁻¹ * ⟪u,D 0 p u⟫_ℂ).re
  have hMeasY : Measurable Y := Complex.continuous_re.measurable.comp
    ((measurable_kernelPair
      (fun v ↦ measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hBclamp
        strength ε (counterterm ε) (q ε) 0 v) u u).const_mul _)
  let pε (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)) := (p.1,p.2 ε)
  have hMP : MeasurePreserving pε (Q : Measure _) μ := by
    simpa only [hLε] using measurePreserving_screeningSupply_projection terminalLogScale q (P : Measure Ω) ε
  have hEq : rough.operator.effectiveObservation (coupling strength) Finset.univ
      (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
      (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε =ᵐ[(Q : Measure _)] Y ∘ pε := by
    filter_upwards [hNoise] with p hp
    rw [canonicalTerminalDiagonal_effectiveObservation_eq (p := Q) (strength := strength) hm V rough.operator f ε p]
    have hτ : rough.operator.τ ε = r^2 := hTime.trans (congrArg (fun x ↦ (finalRadius x)^2) hLε.symm)
    have hCutEq {s t : ℝ} (h : s = t) (hs : 0 < s) (ht : 0 < t) :
        cutoffGreen m s hm hs = cutoffGreen m t hm ht := by
      subst t
      rfl
    simp only [hp,hCutEq hτ (rough.operator.τ_pos ε) (pow_pos hr 2),hUε p,hτ,zero_add]
    change (coupling strength ε)⁻¹ * (⟪u,D 0 (pε p) u⟫_ℂ).re = _
    simp only [Function.comp_apply,Y,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hC : realTestedCumulant (Q : Measure _) (Y ∘ pε) k =
      realTestedCumulant (Q : Measure _)
        (rough.operator.effectiveObservation (coupling strength) Finset.univ
          (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
          (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) k := by
    apply Complex.ofReal_injective
    rw [realTestedCumulant_ofReal,realTestedCumulant_ofReal]
    apply uvOrderedCumulant_congr_ae
    intro _
    exact hEq.symm.mono fun _ h ↦ congrArg Complex.ofReal h
  rw [← hC,realTestedCumulant_comp_measurePreserving hMP Y hMeasY]

end
end FixedMass


