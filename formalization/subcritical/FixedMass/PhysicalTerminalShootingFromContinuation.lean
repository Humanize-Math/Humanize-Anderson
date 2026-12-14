import FixedMass.PhysicalTerminalShootingJump
import FixedMass.PhysicalShootingEndpointBand
import FixedMass.PhysicalContinuationDataInputs
import FixedMass.PhysicalCountertermBootstrapMeanPrefix

/-! Counterterm shooting on the actual geometric screen. The geometry,
initial signs and inserted mean variation are supplied internally. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance physicalTerminalShootingFromContinuationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_eventually_physicalTerminalShooting_of_bounded_continuation_terminal_data {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate strength A : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate)
      (hStrength : 0 < strength) (hA : 0 < A),
      ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let L := logCutoff ε
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let g := coupling strength ε
      let Cmin := -(Cstar*g^2)/r₀^2
      let Cmax := Cstar*g^2/r₀^2
      let ξ := φ.sample W ε
      let hξ := φ.measurable_sample W ε
      let f := (unitTorusConstantDomain : UnitTorusL2)
      let piece := physicalCountertermMeanPiece P L m hm r₀ hBclamp strength ε ξ hξ q s f
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℝ → ℕ → ℝ → Prop),
      let d C := physicalContinuationData P L m hm h₀ hα hBclamp strength ε ξ hξ q s f
        (2*A) tailConstant zMin zMax weakLower weakRate rareRate (momentBefore C) (momentJump C) C
      (∀ j < n, rate ≤ rareRate j) →
      (∀ C ∈ Icc Cmin Cmax, BoundedContinuationInputsWithMeanPrefix n (d C)) →
      (∀ C ∈ Icc Cmin Cmax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
        (d C).History j → (d C).MeanPrefix j v → (d C).weakBefore j v → (d C).momentsBefore j v →
        let speed := s (j+1)-s j
        DifferentiableAt ℝ (piece (2*j) C) v ∧
          |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*(A*g^2)) →
      ∃ C ∈ Icc Cmin Cmax,
        physicalNormalizedMean P L m hm r₀ hBclamp strength ε ξ hξ q f
          (C,terminalPhysicalClock c ε) = 0 ∧
        (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
          |physicalNormalizedMean P L m hm r₀ hBclamp strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < A*g^2) ∧
        (d C).History n ∧ (d C).MeanPrefix n 1 ∧
        (∀ v ∈ Icc (0:ℝ) 1, (d C).weakBefore n v) ∧
        (d C).momentsBefore n 1 ∧ (d C).StrictRough ((d C).tailBefore n 1) ∧
        (∀ p, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hBclamp strength ε C ξ hξ) q).operator p)) := by
  obtain ⟨B₁,hB₁,hClock⟩ := exists_eventually_physicalTerminalShooting_continuous_width_ge hm hδ hδsmall
  obtain ⟨B₂,K,hB₂,hK,hJump⟩ := exists_eventually_physicalTerminalShooting_jump_width_ge hm hδ hδsmall
  let B₀ := max B₁ B₂
  refine ⟨B₀,hB₁.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate strength A hc ha hα hBclamp hStep hSize hRate hStrength hA
  obtain ⟨Cstar,hCstar,hSigns⟩ := exists_eventually_physicalShooting_endpointBand φ W hm hBclamp hStrength hc hSize hA.le
  refine ⟨Cstar,hCstar,?_⟩
  filter_upwards [hClock ((le_max_left B₁ B₂).trans hBwidth) P φ W hc ha hα hBclamp hStep hSize strength,
    hJump ((le_max_right B₁ B₂).trans hBwidth) P φ W hc ha hα hBclamp hStep hSize hRate hStrength hA,
    hSigns,tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)] with ε hClock' hJump' hSigns' hL
  intro hε r₀ rFinal h₀ n L q s g Cmin Cmax ξ hξ f piece
    tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump d hRateAll hInputs hDrift
  obtain ⟨hs,hZero,hEnd,hCut,hCont⟩ := hClock' hε
  obtain ⟨hMinMax,hTerm,hSigns'⟩ := hSigns'
  obtain ⟨hLeft,hRight⟩ := hSigns' q s hZero
  obtain ⟨hCont',hGap⟩ := hCont (fun C hC ↦ (hTerm C hC).2)
  let D := K*(((2*(1+2*B))^4*L^2)*Real.exp (-(rate*L))+Real.exp (-((B/8)^4*L^2)))
  obtain ⟨hD,hBudget,hJump'⟩ := hJump' hε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (zero_lt_one.trans_le hL))
  have hBand : 0 < A*g^2 := mul_pos hA (sq_pos_of_pos hg)
  have hJ (C : ℝ) (hC : C ∈ Icc Cmin Cmax) (j : ℕ) (hj : j < n) (hR : (d C).Rare j) :
      ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1, |piece (2*j+1) C w-piece (2*j+1) C v| ≤ D*|w-v| := by
    let b := q ⟨j,hj⟩
    let q₀ := q ∘ Fin.castLE hj.le
    let U := clampedScreeningInitial hBclamp strength ε C ξ hξ
    let V := physicalScreeningOnProduct m hm U q₀
    let μ := physicalScreeningProductLaw P L q₀
    let q' := physicalStagePrefix q ⟨j,hj⟩
    have hQ : q' ∘ Fin.castSucc = q₀ := by funext l; exact congrArg q (Fin.ext rfl)
    have hB' : q' (Fin.last j) = b := congrArg q (Fin.ext rfl)
    change (if h : j < n then physicalContinuationActivationProbability P L m hm U
      (physicalStagePrefix q ⟨j,h⟩) else 0) ≤ Real.exp (-rareRate j*L) at hR
    rw [dif_pos hj] at hR
    change physicalContinuationActivationProbability P L m hm U q' ≤ _ at hR
    unfold physicalContinuationActivationProbability at hR
    rw [hQ,hB'] at hR
    have hRare : μ {p | screeningEnergy m hm b V p 0 < 5*b.delta} ≤ ENNReal.ofReal (Real.exp (-(rate*L))) := by
      rw [← ofReal_measureReal (μ := μ)]
      exact ENNReal.ofReal_le_ofReal (hR.trans (Real.exp_le_exp.mpr (by
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right (hRateAll j hj) (zero_le_one.trans hL)))))
    exact hJump' C (hTerm C hC).2 j hj hRare
  have hData (C : ℝ) (hC : C ∈ Icc Cmin Cmax) :
      (d C).meanBound = 2*(A*g^2) ∧
      (∀ j ≤ n, (d C).meanBefore j = piece (2*j) C) ∧
      (∀ j < n, (d C).meanDuringJump j = piece (2*j+1) C) ∧ BoundedContinuationInputsWithMeanPrefix n (d C) := by
    refine ⟨?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl,hInputs C hC⟩
    change (2*A)*g^2 = _
    ring
  obtain ⟨C,hC,hZero,hOrd,hHist,hMean,hWeak,hMom,hRough⟩ :=
    exists_physical_tuned_counterterm_of_bounded_continuation_with_mean_prefix_terminal_data
    P L m hm h₀ hBclamp strength ε ξ hξ q s hs f hCut hMinMax hBand le_rfl hD hBudget d
    (hCont' f) hLeft hRight hData hDrift hJ
  change s (n+1) = terminalPhysicalClock c ε at hEnd
  rw [hEnd] at hZero
  exact ⟨C,hC,hZero,hOrd,hHist,hMean,hWeak,hMom,hRough,hGap C hC⟩

set_option maxHeartbeats 2600000 in
theorem exists_eventually_physicalTerminalShooting_of_continuation_terminal_data {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate strength A : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate)
      (hStrength : 0 < strength) (hA : 0 < A),
      ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let L := logCutoff ε
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let g := coupling strength ε
      let Cmin := -(Cstar*g^2)/r₀^2
      let Cmax := Cstar*g^2/r₀^2
      let ξ := φ.sample W ε
      let hξ := φ.measurable_sample W ε
      let f := (unitTorusConstantDomain : UnitTorusL2)
      let piece := physicalCountertermMeanPiece P L m hm r₀ hBclamp strength ε ξ hξ q s f
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℝ → ℕ → ℝ → Prop),
      let d C := physicalContinuationData P L m hm h₀ hα hBclamp strength ε ξ hξ q s f
        (2*A) tailConstant zMin zMax weakLower weakRate rareRate (momentBefore C) (momentJump C) C
      (∀ j < n, rate ≤ rareRate j) →
      (∀ C ∈ Icc Cmin Cmax, ContinuationInputsWithMeanPrefix (d C)) →
      (∀ C ∈ Icc Cmin Cmax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
        (d C).History j → (d C).MeanPrefix j v → (d C).weakBefore j v → (d C).momentsBefore j v →
        let speed := s (j+1)-s j
        DifferentiableAt ℝ (piece (2*j) C) v ∧
          |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*(A*g^2)) →
      ∃ C ∈ Icc Cmin Cmax,
        physicalNormalizedMean P L m hm r₀ hBclamp strength ε ξ hξ q f
          (C,terminalPhysicalClock c ε) = 0 ∧
        (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
          |physicalNormalizedMean P L m hm r₀ hBclamp strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < A*g^2) ∧
        (d C).History n ∧ (d C).MeanPrefix n 1 ∧
        (∀ v ∈ Icc (0:ℝ) 1, (d C).weakBefore n v) ∧
        (d C).momentsBefore n 1 ∧ (d C).StrictRough ((d C).tailBefore n 1) ∧
        (∀ p, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hBclamp strength ε C ξ hξ) q).operator p)) := by
  obtain ⟨B₀,hB₀,hBounded⟩ :=
    exists_eventually_physicalTerminalShooting_of_bounded_continuation_terminal_data hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate strength A hc ha hα hBclamp hStep hSize hRate hStrength hA
  obtain ⟨Cstar,hCstar,hAt⟩ := hBounded hBwidth P φ W hc ha hα hBclamp hStep hSize hRate hStrength hA
  refine ⟨Cstar,hCstar,?_⟩
  filter_upwards [hAt] with ε hAt'
  intro hε r₀ rFinal h₀ n L q s g Cmin Cmax ξ hξ f piece
    tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump d hRateAll hInputs hDrift
  exact hAt' hε tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump hRateAll
    (fun C hC ↦ (hInputs C hC).bounded n) hDrift

set_option maxHeartbeats 3200000 in
theorem exists_eventually_physicalTerminalShooting_of_continuation {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate strength A : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate)
      (hStrength : 0 < strength) (hA : 0 < A),
      ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let L := logCutoff ε
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let g := coupling strength ε
      let Cmin := -(Cstar*g^2)/r₀^2
      let Cmax := Cstar*g^2/r₀^2
      let ξ := φ.sample W ε
      let hξ := φ.measurable_sample W ε
      let f := (unitTorusConstantDomain : UnitTorusL2)
      let piece := physicalCountertermMeanPiece P L m hm r₀ hBclamp strength ε ξ hξ q s f
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℝ → ℕ → ℝ → Prop),
      let d C := physicalContinuationData P L m hm h₀ hα hBclamp strength ε ξ hξ q s f
        (2*A) tailConstant zMin zMax weakLower weakRate rareRate (momentBefore C) (momentJump C) C
      (∀ j < n, rate ≤ rareRate j) →
      (∀ C ∈ Icc Cmin Cmax, ContinuationInputsWithMeanPrefix (d C)) →
      (∀ C ∈ Icc Cmin Cmax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
        (d C).History j → (d C).MeanPrefix j v → (d C).weakBefore j v → (d C).momentsBefore j v →
        let speed := s (j+1)-s j
        DifferentiableAt ℝ (piece (2*j) C) v ∧
          |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*(A*g^2)) →
      ∃ C ∈ Icc Cmin Cmax,
        physicalNormalizedMean P L m hm r₀ hBclamp strength ε ξ hξ q f
          (C,terminalPhysicalClock c ε) = 0 ∧
        (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
          |physicalNormalizedMean P L m hm r₀ hBclamp strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < A*g^2) ∧
        (d C).History n ∧ (d C).StrictRough ((d C).tailBefore n 1) ∧
        (∀ p, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hBclamp strength ε C ξ hξ) q).operator p)) := by
  obtain ⟨B₀,hB₀,h⟩ := exists_eventually_physicalTerminalShooting_of_continuation_terminal_data hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate strength A hc ha hα hBclamp hStep hSize hRate hStrength hA
  obtain ⟨Cstar,hCstar,h⟩ := h hBwidth P φ W hc ha hα hBclamp hStep hSize hRate hStrength hA
  refine ⟨Cstar,hCstar,h.mono ?_⟩
  intro ε h hε r₀ rFinal h₀ n L q s g Cmin Cmax ξ hξ f piece
    tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump d hRateAll hInputs hDrift
  obtain ⟨C,hC,hZero,hOrd,hHist,_,_,_,hRough,hGap⟩ := h hε tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump hRateAll hInputs hDrift
  exact ⟨C,hC,hZero,hOrd,hHist,hRough,hGap⟩

end FixedMass
