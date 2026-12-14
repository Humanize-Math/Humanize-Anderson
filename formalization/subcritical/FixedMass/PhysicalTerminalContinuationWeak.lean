import FixedMass.PhysicalContinuationDataWeak
import FixedMass.PhysicalTerminalShootingIntervalGeometry

/-! Weak ordinary continuation on the actual physical terminal
schedule, with the constants fixed before the lower tail threshold. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalContinuationWeakUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalTerminalContinuation_weak_uniform_rate
    {m δ α zMax : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hα' : α ≤ 1/10) (hzMax : 0 < zMax) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {c₀ : ℝ}, 0 < c₀ →
      ∃ Bweak Cweak dWeak : ℝ, 0 < Bweak ∧ 0 < Cweak ∧ 0 < dWeak ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a Bclamp : ℝ} (hc : 0 < c) (ha : 1 < a) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (strength : ℝ),
      ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let L := logCutoff ε
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      ∀ (counterterm meanConstant zMin : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let d := physicalContinuationData P L m hm h₀ hα hBclamp strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
        meanConstant c₀ zMin zMax (max (Bweak*zMin) (Cweak/Real.sqrt L)) dWeak rareRate
        momentBefore momentJump counterterm
      |counterterm| * r₀^2 ≤ 1/8 → 0 ≤ zMin → zMin ≤ zMax →
      ∀ i, d.History i → d.Rough (d.tailBefore i 0) →
        ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u := by
  obtain ⟨B₀,hB₀,hGeo⟩ := exists_eventually_physicalTerminalShooting_interval_geometry hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro c₀ hc₀
  obtain ⟨Bweak,Cweak,dWeak,hBweak,hCweak,hdWeak,hWeak⟩ :=
    exists_physicalContinuationData_weakOnInterval_uniform hm hδ hα hα' hc₀ hzMax
  refine ⟨Bweak,Cweak,dWeak,hBweak,hCweak,hdWeak,?_⟩
  intro B hBwidth Ω _ P _ φ W c a Bclamp hc ha hBclamp hStep hSize strength
  filter_upwards [hGeo hBwidth P φ W hc ha hα hBclamp hStep hSize strength,
    tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)] with ε hGeo' hL
  intro hε r₀ rFinal h₀ n q s counterterm meanConstant zMin rareRate momentBefore momentJump d
    hTerm hzMin hzOrder
  let L := logCutoff ε
  obtain ⟨hSize',hGap⟩ := hGeo' hε
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs : Monotone s := physicalTerminalShootingClock_monotone ha.le
  exact hWeak hzMin hzOrder P φ W hL₀ h₀ hBclamp hε strength counterterm meanConstant q s hs
    (unitTorusConstantDomain : UnitTorusL2) rareRate momentBefore momentJump hSize'
    (fun i hi _ u hu ↦ hGap counterterm hTerm i hi u hu)

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalTerminalContinuation_weak
    {m δ α c₀ zMax : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hα' : α ≤ 1/10) (hc₀ : 0 < c₀) (hzMax : 0 < zMax) :
    ∃ B₀ Bweak Cweak dWeak : ℝ, 16 ≤ B₀ ∧ 0 < Bweak ∧ 0 < Cweak ∧ 0 < dWeak ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a Bclamp : ℝ} (hc : 0 < c) (ha : 1 < a) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (strength : ℝ),
      ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let L := logCutoff ε
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      ∀ (counterterm meanConstant zMin : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let d := physicalContinuationData P L m hm h₀ hα hBclamp strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
        meanConstant c₀ zMin zMax (max (Bweak*zMin) (Cweak/Real.sqrt L)) dWeak rareRate
        momentBefore momentJump counterterm
      |counterterm| * r₀^2 ≤ 1/8 → 0 ≤ zMin → zMin ≤ zMax →
      ∀ i, d.History i → d.Rough (d.tailBefore i 0) →
        ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u := by
  obtain ⟨B₀,hB₀,hUniform⟩ := exists_eventually_physicalTerminalContinuation_weak_uniform_rate hm hδ hδsmall hα hα' hzMax
  obtain ⟨Bweak,Cweak,dWeak,hBweak,hCweak,hdWeak,h⟩ := hUniform hc₀
  exact ⟨B₀,Bweak,Cweak,dWeak,hB₀,hBweak,hCweak,hdWeak,h⟩

end FixedMass
