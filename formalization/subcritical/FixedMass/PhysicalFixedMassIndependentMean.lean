import FixedMass.PhysicalFixedMassIndependentCopy
import FixedMass.PhysicalScreeningHistoryConditioning
import FixedMass.PhysicalScreeningReordering

/-! The screened normalized mean at the selected counterterm is invariant
under enlarging the white-noise probability space. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance independentMean_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalScreeningOnProduct_operator_congr_value {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    {m : ℝ} (hm : 0 < m) (q : Fin n → ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (U' : ScreeningPotentialSection Ξ)
    (p : Ω) (p' : Ξ) (cfg : Fin n → UnitTorusCandidate) (hv : ∀ x, U.value (p,x) = U'.value (p',x)) :
    (physicalScreeningOnProduct m hm U q).operator (p,cfg) =
      (physicalScreeningOnProduct m hm U' q).operator (p',cfg) := by
  let S (i : Fin n) : ScreeningStep Ω := ⟨q i,fun _ => cfg i,measurable_const⟩
  let S' (i : Fin n) : ScreeningStep Ξ := ⟨q i,fun _ => cfg i,measurable_const⟩
  exact (physicalScreeningOnProduct_operator_fixedConfig m hm U q cfg p).trans
    ((physicalScreeningPath_ofFn_operator_eq_of_sameEntries m hm U U' S S' p p'
      (fun _ => rfl) (fun _ _ => Iff.rfl) hv).trans
      (physicalScreeningOnProduct_operator_fixedConfig m hm U' q cfg p').symm)

private theorem integral_physicalScreeningOnProduct_pullback {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {π : Ξ → Ω} (hπ : MeasurePreserving π Q P)
    {m : ℝ} (hm : 0 < m) (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (U' : ScreeningPotentialSection Ξ)
    (hv : ∀ᵐ p ∂Q, ∀ x, U'.value (p,x) = U.value (π p,x))
    (F : UnitTorusOperator → ℝ)
    (hF : Measurable (F ∘ (physicalScreeningOnProduct m hm U q).operator)) :
    (∫ p, F ((physicalScreeningOnProduct m hm U' q).operator p) ∂physicalScreeningProductLaw Q L q) =
      ∫ p, F ((physicalScreeningOnProduct m hm U q).operator p) ∂physicalScreeningProductLaw P L q := by
  let cfg := Fin n → UnitTorusCandidate
  let π' : Ξ × cfg → Ω × cfg := Prod.map π id
  have hπ' : MeasurePreserving π' (physicalScreeningProductLaw Q L q) (physicalScreeningProductLaw P L q) := by
    refine ⟨hπ.measurable.prodMap measurable_id,?_⟩
    unfold physicalScreeningProductLaw
    rw [show π' = Prod.map π id from rfl,← Measure.map_prod_map _ _ hπ.measurable measurable_id,
      hπ.map_eq,Measure.map_id]
  let V := physicalScreeningOnProduct m hm U q
  let V' := physicalScreeningOnProduct m hm U' q
  have hξ : ∀ᵐ p ∂(physicalScreeningProductLaw Q L q), ∀ x, U'.value (p.1,x) = U.value (π p.1,x) :=
    (measurePreserving_physicalScreeningProductLaw_fst Q L q).quasiMeasurePreserving.ae hv
  have hV : V'.operator =ᵐ[physicalScreeningProductLaw Q L q] V.operator ∘ π' := by
    filter_upwards [hξ] with p hp
    exact physicalScreeningOnProduct_operator_congr_value hm q U' U p.1 (π p.1) p.2 hp
  calc
    _ = ∫ p, (F ∘ V.operator) (π' p) ∂physicalScreeningProductLaw Q L q :=
      integral_congr_ae (hV.mono fun _ eq ↦ congrArg F eq)
    _ = _ := by
      have h := integral_map (μ := physicalScreeningProductLaw Q L q) hπ'.measurable.aemeasurable
        (f := F ∘ V.operator) hF.aestronglyMeasurable
      rw [hπ'.map_eq] at h
      exact h.symm

set_option maxHeartbeats 800000 in
theorem physicalNormalizedMean_whiteNoise_pullback {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {π : Ξ → Ω} (hπ : MeasurePreserving π Q P)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ B ε : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hB : 0 ≤ B) (hε : 0 < ε)
    (L strength : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (f : UnitTorusL2) (y : ℝ × ℝ) :
    physicalNormalizedMean Q L m hm r₀ hB strength ε (φ.sample (W.pullback hπ) ε)
        (φ.measurable_sample (W.pullback hπ) ε) q f y =
      physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) q f y := by
  let U := clampedScreeningInitial hB strength ε y.1 (φ.sample W ε) (φ.measurable_sample W ε)
  let U' := clampedScreeningInitial hB strength ε y.1 (φ.sample (W.pullback hπ) ε)
    (φ.measurable_sample (W.pullback hπ) ε)
  have hv : ∀ᵐ p ∂Q, ∀ x, U'.value (p,x) = U.value (π p,x) := by
    filter_upwards [φ.ae_sample_pullback W hπ hε] with p hp
    intro x
    change φ.sample (W.pullback hπ) ε p = φ.sample W ε (π p) at hp
    change (clampedPotential B strength ε (φ.sample (W.pullback hπ) ε p) x).re-y.1 =
      (clampedPotential B strength ε (φ.sample W ε (π p)) x).re-y.1
    rw [hp]
  let F (A : UnitTorusOperator) :=
    cutoffTime r₀ y.2 * (kernelPair (effectivePotential (cutoffGreenLog m hm r₀ y.2) A) f f).re
  let V := physicalScreeningOnProduct m hm U q
  let t := cutoffTime r₀ y.2
  have ht : 0 < t := cutoffTime_pos hr₀ y.2
  have hK : cutoffGreenLog m hm r₀ y.2 = cutoffGreen m t hm ht := cutoffGreenPath_of_pos hm ht
  have hAction (g : UnitTorusL2) :
      Measurable (fun p ↦ effectivePotential (cutoffGreen m t hm ht) (V.operator p) g) :=
    measurable_fst.comp (V.measurable_effectiveAction m t hm ht g)
  have hF : Measurable (F ∘ V.operator) := by
    change Measurable (fun p ↦ t*(kernelPair (effectivePotential (cutoffGreenLog m hm r₀ y.2) (V.operator p)) f f).re)
    rw [hK]
    exact (Complex.continuous_re.measurable.comp (measurable_kernelPair hAction f f)).const_mul t
  exact integral_physicalScreeningOnProduct_pullback hπ hm L q U U' hv F hF

theorem physicalTerminalCountertermAtZero_whiteNoise_pullback {Ω Ξ : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
    {π : Ξ → Ω} (hπ : MeasurePreserving π (Q : Measure Ξ) (P : Measure Ω))
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m c a D : ℝ} (hm : 0 < m) (hc : 0 < c) (ha : 1 < a) (hD : 0 ≤ D)
    (B δ strength : ℝ) (C : ℝ → ℝ) :
    physicalTerminalCountertermAtZero Q φ (W.pullback hπ) hm hc ha hD B δ strength C ↔
      physicalTerminalCountertermAtZero P φ W hm hc ha hD B δ strength C := by
  unfold physicalTerminalCountertermAtZero
  have heq : ∀ᶠ ε in cutoffFilter,
      let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hc ε) ha B δ
      physicalNormalizedMean (Q : Measure Ξ) (logCutoff ε) m hm (c*ε) hD strength ε
          (φ.sample (W.pullback hπ) ε) (φ.measurable_sample (W.pullback hπ) ε) q
          (unitTorusConstantDomain : UnitTorusL2) (C ε,terminalPhysicalClock c ε) =
        physicalNormalizedMean (P : Measure Ω) (logCutoff ε) m hm (c*ε) hD strength ε
          (φ.sample W ε) (φ.measurable_sample W ε) q
          (unitTorusConstantDomain : UnitTorusL2) (C ε,terminalPhysicalClock c ε) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact physicalNormalizedMean_whiteNoise_pullback hπ φ W hm (mul_pos hc hε) hD hε _ _ _ _ _
  constructor
  · intro h
    filter_upwards [heq,h] with ε heq h
    exact heq.symm.trans h
  · intro h
    filter_upwards [heq,h] with ε heq h
    exact heq.trans h

end FixedMass
