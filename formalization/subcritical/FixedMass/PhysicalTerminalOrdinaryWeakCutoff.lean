import FixedMass.PhysicalTerminalOrdinaryShooting
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The covariance hierarchy can use a larger rough threshold than the
ordinary continuation. The higher logarithmic power is only used to read
the same physical history in the hierarchy. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryWeakCutoffUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem eventually_physicalOrdinary_rgThreshold_covers
    {strength zMax : ℝ} (hStrength : 0 ≤ strength) (hzMax : 0 < zMax)
    (K : ℝ) (k₀ : ℕ) :
    ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let ζ := roughThreshold strength L k₀
      let ζRG := roughThreshold strength L (k₀+1)
      ζ ≤ ζRG ∧ K*ζ ≤ ζRG ∧ ζRG ≤ zMax := by
  filter_upwards [tendsto_logCutoff_atTop.eventually (eventually_mul_roughThreshold_le_succ hStrength 1 k₀),
    tendsto_logCutoff_atTop.eventually (eventually_mul_roughThreshold_le_succ hStrength K k₀),
    ((tendsto_roughThreshold_atTop_zero strength (k₀+1)).comp tendsto_logCutoff_atTop).eventually_le_const hzMax]
    with ε hOne hK hMax
  exact ⟨by simpa only [one_mul] using hOne,hK,hMax⟩

private theorem eventually_physicalOrdinary_rgThreshold_domination
    {strength : ℝ} (hStrength : 0 ≤ strength) (K : ℝ) (k₀ : ℕ) :
    ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let ζ := roughThreshold strength L k₀
      let ζRG := roughThreshold strength L (k₀+1)
      ζ ≤ ζRG ∧ K*ζ ≤ ζRG := by
  filter_upwards [eventually_physicalOrdinary_rgThreshold_covers hStrength one_pos K k₀]
    with ε h
  exact ⟨h.1,h.2.1⟩

set_option maxHeartbeats 4500000 in
theorem exists_eventually_physicalTerminalOrdinaryContinuation_control_weak_cutoff
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass K : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∃ Zinit : ℝ, 0 ≤ Zinit ∧
      ∀ {Aclip Aband : ℝ}, 0 ≤ Aclip → 0 ≤ Aband →
      ∃ (p : ℕ) (E₀ Y₀ Z₀ Γ₀ : ℝ), 0 ≤ E₀ ∧ 0 ≤ Y₀ ∧ 0 ≤ Z₀ ∧ 1 ≤ Γ₀ ∧
      ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g := coupling strength ε
      let Γ := Γ₀*(1+Real.log L)^p
      let R := terminalPhysicalRadius ε
      let M := Bmass*g^2
      let dMargin := ((Bmass-(discriminant strength)⁻¹)/3)*g^2
      let E := E₀*covarianceClockErrorRate strength (2*p) L R
      let S := terminalPhysicalClock c ε
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * r₀^2 ≤ Aclip*g^2 →
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let hr₀ := mul_pos hc hε
      let n := screeningCount r₀ a R
      let q := geometricScreeningSteps (rFinal := R) hr₀ ha B δ
      let s := physicalTerminalShootingClock a S
      let Q := physicalScreeningPrefixes q ⟨r₀,hr₀,B*r₀,δ⟩
      let ζ := roughThreshold strength L k₀
      let ζRG := roughThreshold strength L (k₀+1)
      let d := physicalContinuationData P L m hm hr₀ hα hClamp.le strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
        Aband tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump counterterm
      let r (v : ℝ) := Real.exp v*r₀
      let hr (v : ℝ) := mul_pos (Real.exp_pos v) hr₀
      let ht₀ (v : ℝ) := mul_pos hα (cutoffTime_pos hr₀ v)
      let init := clampedScreeningInitial hClamp.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
      let raw (j : ℕ) := physicalScreeningOnProduct m hm init (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U j).operator
      let b (i : ℕ) (v : ℝ) := physicalArityFullMass (μ i) (mul_pos hα (sq_pos_of_pos (hr v)))
        (ordinaryEffectivePath hm r₀ (raw i).operator v) 2
      let y (j : ℕ) (v : ℝ) := ordinaryCumulantNorm 1 (r v) (removeCumulantDiagonal (α*cutoffTime r₀ v)
        (physicalRelativeCumulant (μ j) (ht₀ v) (fun _ : Fin 1 ↦ V j v) physicalMeanEndpointOrder))
      let z (j : ℕ) (v : ℝ) := ordinaryCumulantNorm 2 (r v) (removeCumulantDiagonal (α*cutoffTime r₀ v)
        (physicalRelativeCumulant (μ j) (ht₀ v) (fun _ : Fin 2 ↦ V j v) coarseCovarianceOrder))
      let arity (j : ℕ) (v : ℝ) := physicalArityProfile (μ j) (ht₀ v) (V j v) (r v) 8
      zMin ≤ ζ → ζRG ≤ zMax → weakLower ≤ K*ζ →
      tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < n, rate ≤ rareRate j) →
      ∀ i ≤ n, ∀ u ∈ Icc (0:ℝ) 1,
      d.History i → d.MeanPrefix i u → (∀ v ∈ Icc (0:ℝ) u, d.weakBefore i v) →
      let T := s i+(s (i+1)-s i)*u
      ‖b i T‖ < M-dMargin ∧
      ‖b i T-(covarianceClockReference strength L T : ℂ)‖ ≤ E*Real.exp ((2*rgCoefficient*M)*T) ∧
      arity i T 1 ≤ ENNReal.ofReal (Γ*g) ∧
      arity i T 3 ≤ ENNReal.ofReal (Γ*g^4) ∧ arity i T 4 ≤ ENNReal.ofReal (Γ*g^5) ∧
      y i T ≤ Y₀*Γ*g^2 ∧ z i T ≤ Zinit*g^2*Real.exp (-2*T)+Z₀*Γ^2*g^4 := by
  obtain ⟨B₀,hB₀,hOrd⟩ := exists_eventually_physicalTerminalOrdinaryContinuation_control hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass K k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨Z,hZ,hOrd⟩ := hOrd hBwidth φ W hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength
    hCrit hBmass (hk₀.trans (Nat.le_succ k₀)) e₃ e₄
  refine ⟨Z,hZ,?_⟩
  intro Aclip Aband hAclip hAband
  obtain ⟨p,E,Y,D,G,hE,hY,hD,hG,hOrd⟩ := hOrd hAclip hAband
  refine ⟨p,E,Y,D,G,hE,hY,hD,hG,?_⟩
  filter_upwards [hOrd,eventually_physicalOrdinary_rgThreshold_domination hStrength.le K k₀]
    with ε hOrd hζRG
  intro r₀ L g Γ R M dMargin E' S hε C hC tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump hr₀ n q s Q ζ ζRG d r hr ht₀ init μ U raw V b y z arity
    hζ hMax hWeak hTail hWRate
  exact hOrd hε C hC tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    ⟨hζ.trans hζRG.1,hMax⟩ (hWeak.trans hζRG.2) hTail hWRate

set_option maxHeartbeats 4500000 in
theorem exists_eventually_physicalTerminalOrdinaryShooting_drift_weak_cutoff
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass K : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∃ A : ℝ, 0 < A ∧ ∀ {Aclip : ℝ}, 0 ≤ Aclip → ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let S := terminalPhysicalClock c ε
      let L := logCutoff ε
      let g := coupling strength ε
      let ζ := roughThreshold strength L k₀
      let ζRG := roughThreshold strength L (k₀+1)
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * r₀^2 ≤ Aclip*g^2 →
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let hr₀ := mul_pos hc hε
      let n := screeningCount r₀ a (terminalPhysicalRadius ε)
      let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) hr₀ ha B δ
      let s := physicalTerminalShootingClock a S
      let ξ := φ.sample W ε
      let hξ := φ.measurable_sample W ε
      let f := (unitTorusConstantDomain : UnitTorusL2)
      let d := physicalContinuationData P L m hm hr₀ hα hClamp.le strength ε ξ hξ q s f
        (2*A) tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump counterterm
      let piece := physicalCountertermMeanPiece P L m hm r₀ hClamp.le strength ε ξ hξ q s f
      zMin ≤ ζ → ζRG ≤ zMax → weakLower ≤ K*ζ →
      tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < n, rate ≤ rareRate j) →
      d.StrictRough (d.tailBefore 0 0) →
      (∀ i, d.History i → d.Rough (d.tailBefore i 0) → ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore i v) →
      ∀ i ≤ n, ∀ u ∈ Ioo (0:ℝ) 1,
      d.History i → d.MeanPrefix i u →
      let speed := s (i+1)-s i
      DifferentiableAt ℝ (piece (2*i) counterterm) u ∧
        |deriv (piece (2*i) counterterm) u-2*speed*piece (2*i) counterterm u| ≤ speed*(A*g^2) := by
  obtain ⟨B₀,hB₀,hDrift⟩ := exists_eventually_physicalTerminalOrdinaryShooting_drift hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass K k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨A,hA,hDrift⟩ := hDrift hBwidth φ W hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength
    hCrit hBmass (hk₀.trans (Nat.le_succ k₀)) e₃ e₄
  refine ⟨A,hA,?_⟩
  intro Aclip hAclip
  filter_upwards [hDrift hAclip,eventually_physicalOrdinary_rgThreshold_domination hStrength.le K k₀]
    with ε hDrift hζRG
  intro r₀ S L g ζ ζRG hε C hC tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump hr₀ n q s ξ hξ f d piece hζ hMax hWeak hTail hWRate
  exact hDrift hε C hC tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    ⟨hζ.trans hζRG.1,hMax⟩ (hWeak.trans hζRG.2) hTail hWRate

set_option maxHeartbeats 4500000 in
theorem exists_eventually_physicalTerminalShooting_of_bounded_ordinary_continuation_weak_cutoff
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass K : ℝ} {k₀ : ℕ}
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
      let ζRG := roughThreshold strength L (k₀+1)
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
      zMin ≤ ζ → ζRG ≤ zMax → weakLower ≤ K*ζ →
      tailRate ≤ tailConstant → tailRate ≤ weakRate →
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
  obtain ⟨B₀,hB₀,hShoot⟩ := exists_eventually_physicalTerminalShooting_of_bounded_ordinary_continuation hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass K k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨A,Cstar,hA,hCstar,hShoot⟩ :=
    hShoot hBwidth φ W hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength
      hCrit hBmass (hk₀.trans (Nat.le_succ k₀)) e₃ e₄
  refine ⟨A,Cstar,hA,hCstar,?_⟩
  filter_upwards [hShoot,eventually_physicalOrdinary_rgThreshold_domination hStrength.le K k₀]
    with ε hShoot hζRG
  intro r₀ S L g ζ ζRG Cmin Cmax hε hr₀ R n q s ξ hξ f
    tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump d hζ hMax hWeak hTail hWRate
  exact hShoot hε tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    ⟨hζ.trans hζRG.1,hMax⟩ (hWeak.trans hζRG.2) hTail hWRate

end FixedMass

