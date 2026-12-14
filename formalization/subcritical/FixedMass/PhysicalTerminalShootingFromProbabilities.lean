import FixedMass.PhysicalTerminalContinuationAssembly
import FixedMass.PhysicalTerminalGeometricBudget
import FixedMass.PhysicalTerminalOrdinaryWeakCutoff
import FixedMass.PhysicalTerminalSupply

/-! The finite physical shooting argument uses the pre-stage estimates at
every counterterm in its band and the exact partial-insertion estimate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 3400 in
theorem exists_eventually_physicalTerminalShooting_bounded_inputs
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α D strength ν γ before rate z₁ Cstar A Bweak Cweak dWeak : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hD : 0 ≤ D)
      (hStep : a^2 ≤ 1+δ/2) (hSize : D*c^2 ≤ 1/8) (hStrength : 0 < strength)
      (hγ : 0 < γ) (hRate : 0 ≤ rate) (hBefore : rate < before) (hRateRare : rate*z₁^2 < γ/2)
      (hz₁ : 0 < z₁) (hk₀ : 1 ≤ k₀) (hCweak : 0 ≤ Cweak)
      (hBudget : ∀ t ∈ Icc (0:ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t),
      let ζ (ε : ℝ) := roughThreshold strength (logCutoff ε) k₀
      let weakLower (ε : ℝ) := max (Bweak*ζ ε) (Cweak/Real.sqrt (logCutoff ε))
      let rareRate := physicalTerminalGeometricRareRate strength ν c a
      let n (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) (hε : 0 < ε) :=
        geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (mul_pos hc hε) ha B δ
      let s (ε : ℝ) := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let I (ε : ℝ) := {C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ Cstar*(coupling strength ε)^2}
      let d (ε : ℝ) (p : I ε) := physicalContinuationData P (logCutoff ε) m hm
        (mul_pos hc p.2.1) hα hD strength ε (φ.sample W ε) (φ.measurable_sample W ε) (q ε p.2.1) (s ε)
        (unitTorusConstantDomain : UnitTorusL2) (2*A) rate (ζ ε) z₁ (weakLower ε) dWeak (rareRate ε)
        (fun _ _ ↦ True) (fun _ _ ↦ True) p.val
      (∀ᶠ ε in cutoffFilter, ∀ p : I ε,
        (d ε p).StrictRough ((d ε p).tailBefore 0 0) ∧
        (∀ i < n ε, (d ε p).tailBefore (i+1) 0 = (d ε p).tailDuringJump i 1) ∧
        ∀ i ≤ n ε, (d ε p).History i → (d ε p).Rough ((d ε p).tailBefore i 0) →
          ∀ u ∈ Icc (0:ℝ) 1, (d ε p).weakBefore i u) →
      (∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i ≤ n ε, (d ε p).History i → ∀ u ∈ Icc (0:ℝ) 1,
        (d ε p).MeanPrefix i u → (d ε p).weakBefore i u → (d ε p).momentsBefore i u →
        ∀ z ∈ Icc (d ε p).zMin (d ε p).zMax,
          (d ε p).tailBefore i u (7*z/8) < Real.exp (-(before*logCutoff ε*z^2))) →
      (∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i < n ε,
        (d ε p).History i → (d ε p).MeanPrefix i 1 → (d ε p).weakBefore i 1 →
        (d ε p).activationProbability i ≤ (d ε p).rareBound i/2) →
      ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
        let r₀ := c*ε
        let g := coupling strength ε
        let L := logCutoff ε
        let sub : {x : ℝ // 0 < x} := ⟨r₀,mul_pos hc hε⟩
        let micro : {x : ℝ // 0 < x} := ⟨terminalMicroscopicRadius c ε,terminalMicroscopicRadius_pos hc ε⟩
        let d' (C : ℝ) := physicalContinuationData P L m hm sub.property hα hD strength ε (φ.sample W ε)
          (φ.measurable_sample W ε) (geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) micro.property ha B δ)
          (s ε) (unitTorusConstantDomain : UnitTorusL2) (2*A) rate (ζ ε) z₁ (weakLower ε) dWeak (rareRate ε)
          (fun _ _ ↦ True) (fun _ _ ↦ True) C
        roughThreshold strength L (k₀+1) ≤ z₁ ∧
        weakLower ε ≤ max 1 (max Bweak (Cweak/strength))*ζ ε ∧
        ∀ C ∈ Icc (-(Cstar*g^2)/r₀^2) (Cstar*g^2/r₀^2),
          BoundedContinuationInputsWithMeanPrefix (screeningCount micro.val a (terminalPhysicalRadius ε)) (d' C) := by
  obtain ⟨B₀,hB₀,hJump⟩ := exists_eventually_physicalTerminalOrdinary_jumpStrict_from_margin hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α D strength ν γ before rate z₁ Cstar A Bweak Cweak dWeak k₀
    hc ha hα hD hStep hSize hStrength hγ hRate hBefore hRateRare hz₁ hk₀ hCweak hBudget
    ζ weakLower rareRate n q s I d hEntry hMargin hRare
  filter_upwards [hEntry,hMargin,hRare,hJump hBwidth φ W hc ha hα hD hStep hSize hγ hStrength hRate hBefore hRateRare hk₀,
    eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ 1 k₀,
    tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ),Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)]
    with ε hEntry hMargin hRare hJump hζ hL hε'
  intro hε r₀ g L sub micro d'
  refine ⟨hζ.2.2,physicalContinuation_weakLower_le hStrength hL hCweak k₀,?_⟩
  have hMicro : micro = sub := Subtype.ext (if_pos hε)
  intro C hBand
  have hC : |C| * r₀^2 ≤ Cstar*g^2 := abs_mul_sq_le_of_mem_counterterm_band sub.property hBand
  let p : I ε := ⟨C,hε,hC⟩
  let f : UnitTorusL2 := unitTorusConstantDomain
  have hRareRate (i : ℕ) (hi : i < n ε) : γ ≤ rareRate ε i :=
    physicalTerminalGeometricRareRate_ge (B := B) (δ := δ) hc hε hε'.2 ha hBudget ⟨i,hi⟩
  have hJ (i : ℕ) (hi : i < n ε) (hAct : (d ε p).activationProbability i ≤ Real.exp (-(rareRate ε i*L)))
      (hPre : ∀ z ∈ Icc (ζ ε) z₁, (d ε p).tailBefore i 1 (7*z/8) ≤ Real.exp (-(before*L*z^2))) :
      ∀ θ ≥ 0, (d ε p).StrictRough ((d ε p).tailDuringJump i θ) :=
    hJump hε C hC (2*A) (weakLower ε) dWeak (rareRate ε) (fun _ _ ↦ True) (fun _ _ ↦ True)
      i hi hAct (hRareRate i hi) hPre
  have hzMin : 0 ≤ ζ ε := (div_nonneg hStrength.le (Real.sqrt_nonneg _)).trans
    (roughThreshold_lower_of_one_le hStrength hL k₀)
  obtain ⟨hInitial,hNext,hWeak⟩ := hEntry p
  have hBound : BoundedContinuationInputsWithMeanPrefix (n ε) (d ε p) :=
    physicalContinuationData_bounded_of_probability_improvements P L m hm sub.property hα hD strength ε
      (φ.sample W ε) (φ.measurable_sample W ε) (q ε hε) (s ε) f (2*A) rate (ζ ε) z₁ (weakLower ε) dWeak
      (rareRate ε) C (zero_le_one.trans hL) hzMin hBefore.le hInitial hNext hWeak (hMargin p) (hRare p) hJ
  let Bounded (b : {x : ℝ // 0 < x}) := BoundedContinuationInputsWithMeanPrefix
    (screeningCount b.val a (terminalPhysicalRadius ε))
    (physicalContinuationData P L m hm sub.property hα hD strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      (geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) b.property ha B δ) (s ε) f (2*A) rate
      (ζ ε) z₁ (weakLower ε) dWeak (rareRate ε) (fun _ _ ↦ True) (fun _ _ ↦ True) C)
  have hSub : Bounded sub := hBound
  have hFinal : Bounded micro := hMicro.symm ▸ hSub
  exact hFinal

end FixedMass
