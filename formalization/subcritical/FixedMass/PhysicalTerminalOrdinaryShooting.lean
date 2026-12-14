import FixedMass.PhysicalTerminalShootingFromContinuation
import FixedMass.PhysicalTerminalOrdinaryShootingDrift

/-! Counterterm shooting with the ordinary flow drift furnished by the
physical hierarchy on the preceding continuation history. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryShootingUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4500000 in
theorem exists_eventually_physicalTerminalShooting_of_bounded_ordinary_continuation
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∃ A Cstar : ℝ, 0 < A ∧ 0 < Cstar ∧ ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let S := terminalPhysicalClock c ε
      let L := logCutoff ε
      let g := coupling strength ε
      let ζ := roughThreshold strength L k₀
      let Cmin := -(Cstar*g^2)/r₀^2
      let Cmax := Cstar*g^2/r₀^2
      ∀ hε : 0 < ε,
      let hr₀ := mul_pos hc hε
      let R := terminalPhysicalRadius ε
      let n := screeningCount r₀ a R
      let q := geometricScreeningSteps (rFinal := R) hr₀ ha B δ
      let s := physicalTerminalShootingClock a S
      let ξ := φ.sample W ε
      let hξ := φ.measurable_sample W ε
      let f := (unitTorusConstantDomain : UnitTorusL2)
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℝ → ℕ → ℝ → Prop),
      let d C := physicalContinuationData P L m hm hr₀ hα hClamp.le strength ε ξ hξ q s f
        (2*A) tailConstant zMin zMax weakLower weakRate rareRate (momentBefore C) (momentJump C) C
      ζ ∈ Icc zMin zMax → weakLower ≤ ζ → tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < n, rate ≤ rareRate j) →
      (∀ C ∈ Icc Cmin Cmax, BoundedContinuationInputsWithMeanPrefix n (d C)) →
      ∃ C ∈ Icc Cmin Cmax,
        physicalNormalizedMean P L m hm r₀ hClamp.le strength ε ξ hξ q f (C,S) = 0 ∧
        (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
          |physicalNormalizedMean P L m hm r₀ hClamp.le strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < A*g^2) ∧
        (d C).History n ∧ (d C).MeanPrefix n 1 ∧
        (∀ v ∈ Icc (0:ℝ) 1, (d C).weakBefore n v) ∧ (d C).momentsBefore n 1 ∧
        (d C).StrictRough ((d C).tailBefore n 1) ∧
        (∀ p, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hClamp.le strength ε C ξ hξ) q).operator p)) := by
  obtain ⟨B₁,hB₁,hOrd⟩ := exists_eventually_physicalTerminalOrdinaryShooting_drift hm hδ hδsmall
  obtain ⟨B₂,hB₂,hShoot⟩ := exists_eventually_physicalTerminalShooting_of_bounded_continuation_terminal_data hm hδ hδsmall
  let B₀ := max B₁ B₂
  refine ⟨B₀,hB₁.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨A,hA,hDrift⟩ := hOrd ((le_max_left B₁ B₂).trans hBwidth) φ W
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨Cstar,hCstar,hShoot⟩ := hShoot ((le_max_right B₁ B₂).trans hBwidth) P φ W
    hc ha hα hClamp.le hStep hSize hRate hStrength hA
  refine ⟨A,Cstar,hA,hCstar,?_⟩
  filter_upwards [hShoot,hDrift hCstar.le] with ε hShoot hDrift
  intro r₀ S L g ζ Cmin Cmax hε hr₀ R n q s ξ hξ f
    tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump d
    hz hzWeak hTail hWeakRate hRare hInputs
  refine hShoot hε tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump hRare hInputs ?_
  intro C hC i hi u hu hHistory hMean hWeak hMom
  have hCbound : |C| * r₀^2 ≤ Cstar*g^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr₀)).mp
    refine abs_le.mpr ⟨?_,hC.2⟩
    rw [← neg_div]
    exact hC.1
  have hI := hInputs C hC
  have hWeakAll (j : ℕ) (hHist : (d C).History j) (hLeft : (d C).Rough ((d C).tailBefore j 0))
      (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : (d C).weakBefore j v := by
    by_cases hj : j ≤ n
    · exact hI.weakOnInterval j hj hHist hLeft v hv
    · have hj' : ¬ j ≤ screeningCount (c*ε) a R := hj
      simp only [d,physicalContinuationData,dif_neg hj']
      intro z _
      exact Real.exp_nonneg _
  exact hDrift hε C hCbound tailConstant zMin zMax weakLower weakRate rareRate (momentBefore C) (momentJump C)
    hz hzWeak hTail hWeakRate hRare hI.initial hWeakAll i hi u hu hHistory hMean

set_option maxHeartbeats 2600000 in
theorem exists_eventually_physicalTerminalShooting_of_ordinary_continuation
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∃ A Cstar : ℝ, 0 < A ∧ 0 < Cstar ∧ ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let S := terminalPhysicalClock c ε
      let L := logCutoff ε
      let g := coupling strength ε
      let ζ := roughThreshold strength L k₀
      let Cmin := -(Cstar*g^2)/r₀^2
      let Cmax := Cstar*g^2/r₀^2
      ∀ hε : 0 < ε,
      let hr₀ := mul_pos hc hε
      let R := terminalPhysicalRadius ε
      let n := screeningCount r₀ a R
      let q := geometricScreeningSteps (rFinal := R) hr₀ ha B δ
      let s := physicalTerminalShootingClock a S
      let ξ := φ.sample W ε
      let hξ := φ.measurable_sample W ε
      let f := (unitTorusConstantDomain : UnitTorusL2)
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℝ → ℕ → ℝ → Prop),
      let d C := physicalContinuationData P L m hm hr₀ hα hClamp.le strength ε ξ hξ q s f
        (2*A) tailConstant zMin zMax weakLower weakRate rareRate (momentBefore C) (momentJump C) C
      ζ ∈ Icc zMin zMax → weakLower ≤ ζ → tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < n, rate ≤ rareRate j) →
      (∀ C ∈ Icc Cmin Cmax, ContinuationInputsWithMeanPrefix (d C)) →
      ∃ C ∈ Icc Cmin Cmax,
        physicalNormalizedMean P L m hm r₀ hClamp.le strength ε ξ hξ q f (C,S) = 0 ∧
        (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
          |physicalNormalizedMean P L m hm r₀ hClamp.le strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < A*g^2) ∧
        (d C).History n ∧ (d C).MeanPrefix n 1 ∧
        (∀ v ∈ Icc (0:ℝ) 1, (d C).weakBefore n v) ∧ (d C).momentsBefore n 1 ∧
        (d C).StrictRough ((d C).tailBefore n 1) ∧
        (∀ p, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hClamp.le strength ε C ξ hξ) q).operator p)) := by
  obtain ⟨B₀,hB₀,hBounded⟩ :=
    exists_eventually_physicalTerminalShooting_of_bounded_ordinary_continuation hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨A,Cstar,hA,hCstar,hAt⟩ := hBounded hBwidth φ W hc ha hα hα' hClamp hStep hSize
    hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  refine ⟨A,Cstar,hA,hCstar,?_⟩
  filter_upwards [hAt] with ε hAt'
  intro r₀ S L g ζ Cmin Cmax hε hr₀ R n q s ξ hξ f
    tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump d
    hζ hWeak hTail hWeakRate hRates hInput
  exact hAt' hε tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    hζ hWeak hTail hWeakRate hRates (fun C hC ↦ (hInput C hC).bounded n)

end FixedMass
