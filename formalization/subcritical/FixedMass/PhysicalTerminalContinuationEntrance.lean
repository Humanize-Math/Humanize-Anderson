import FixedMass.PhysicalTerminalContinuationAssembly
import FixedMass.PhysicalTerminalOrdinaryWeakCutoff

/-! The initial strict and subsequent weak estimates are uniform over
the physical counterterm band, with the rate selected before that band. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalTerminalContinuation_entrance
    {m δ α z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hα' : α ≤ 1/10) (hz₁ : 0 < z₁) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a D strength : ℝ} (hc : 0 < c) (ha : 1 < a) (hD : 0 ≤ D)
      (hStep : a^2 ≤ 1+δ/2) (hSize : D*c^2 ≤ 1/8) (hStrength : 0 < strength)
      {k₀ : ℕ} (hk₀ : 1 ≤ k₀),
      ∃ bInit > 0, ∀ {rate : ℝ}, 0 < rate → rate ≤ bInit →
      ∃ Bweak Cweak dWeak : ℝ, 0 < Bweak ∧ 0 < Cweak ∧ 0 < dWeak ∧
      ∀ {Sclip : ℝ}, 0 ≤ Sclip → ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let ζ := roughThreshold strength L k₀
      let n := screeningCount r₀ a (terminalPhysicalRadius ε)
      ∀ hε : 0 < ε,
      let h₀ := mul_pos hc hε
      let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      ∀ (C meanConstant : ℝ) (rareRate : ℕ → ℝ) (momentBefore momentJump : ℕ → ℝ → Prop),
      let d := physicalContinuationData P L m hm h₀ hα hD strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        q s (unitTorusConstantDomain : UnitTorusL2) meanConstant rate ζ z₁
        (max (Bweak*ζ) (Cweak/Real.sqrt L)) dWeak rareRate momentBefore momentJump C
      |C| * r₀^2 ≤ Sclip*(coupling strength ε)^2 →
      d.StrictRough (d.tailBefore 0 0) ∧
      (∀ i < n, d.tailBefore (i+1) 0 = d.tailDuringJump i 1) ∧
      (∀ i ≤ n, d.History i → d.Rough (d.tailBefore i 0) → ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u) := by
  obtain ⟨B₀,hB₀,hWeak⟩ := exists_eventually_physicalTerminalContinuation_weak_uniform_rate hm hδ hδsmall hα hα' hz₁
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a D strength hc ha hD hStep hSize hStrength k₀ hk₀
  have hB := ((by norm_num : (0:ℝ) ≤ 16).trans hB₀).trans hBwidth
  obtain ⟨bInit,hbInit,hInitial⟩ := exists_eventually_physicalContinuationData_initial_uniform_counterterm
    φ W hm hδ hδsmall hα hc hD hSize hStrength hk₀
  refine ⟨bInit,hbInit,?_⟩
  intro rate hRate hRateInit
  obtain ⟨Bweak,Cweak,dWeak,hBweak,hCweak,hdWeak,hWeak⟩ := hWeak hRate
  refine ⟨Bweak,Cweak,dWeak,hBweak,hCweak,hdWeak,?_⟩
  intro Sclip hSclip
  have hClip : Tendsto (fun ε ↦ Sclip*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul Sclip
  filter_upwards [hInitial hSclip,hWeak hBwidth P φ W hc ha hD hStep hSize strength,
    eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hB hStep,
    hClip.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ),
    eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ 1 k₀] with ε hInitial hWeak hClock hClip hL hζ
  intro r₀ L ζ n hε h₀ q s C meanConstant rareRate momentBefore momentJump d hCounterterm
  let f : UnitTorusL2 := unitTorusConstantDomain
  let weakLower := max (Bweak*ζ) (Cweak/Real.sqrt L)
  have hCut := (hClock hε).2.2.2.2.2.2.1
  have hZero := (hClock hε).2.1
  have hStrong := hInitial hε C hCounterterm q s hZero f meanConstant z₁ weakLower dWeak rareRate
    momentBefore momentJump
  have hzMin : 0 ≤ ζ := (div_nonneg hStrength.le (Real.sqrt_nonneg _)).trans
    (roughThreshold_lower_of_one_le hStrength hL k₀)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    refine (hStrong z hz).trans_le ?_
    change Real.exp (-bInit*L*z^2) ≤ Real.exp (-rate*L*z^2)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hRateInit) (zero_le_one.trans hL)) (sq_nonneg _))
  · exact fun i _ ↦ physicalContinuationData_nextTail P L m hm h₀ hα hD strength ε (φ.sample W ε)
      (φ.measurable_sample W ε) q s f hCut meanConstant rate ζ z₁ weakLower dWeak rareRate momentBefore
      momentJump C i
  · exact fun i _ ↦ hWeak hε C meanConstant ζ rareRate momentBefore momentJump
      (hCounterterm.trans hClip) hzMin (hζ.1.trans hζ.2.2) i

end FixedMass
