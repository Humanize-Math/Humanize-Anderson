import FixedMass.PhysicalTerminalOrdinaryContinuation
import FixedMass.PhysicalMeanClockUniformDriver
import FixedMass.PhysicalCountertermMeanZeroSpeed
import FixedMass.ContinuationMeanPrefixWeak

/-! The mean shooting constant is selected before the counterterm band.
The drift on a reached interval follows from its actual ordinary hierarchy. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryShootingDriftUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6700000 in
theorem exists_eventually_physicalTerminalOrdinaryShooting_drift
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
      ∃ A : ℝ, 0 < A ∧ ∀ {Aclip : ℝ}, 0 ≤ Aclip → ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let S := terminalPhysicalClock c ε
      let L := logCutoff ε
      let g := coupling strength ε
      let ζ := roughThreshold strength L k₀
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
      ζ ∈ Icc zMin zMax → weakLower ≤ ζ → tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < n, rate ≤ rareRate j) →
      d.StrictRough (d.tailBefore 0 0) →
      (∀ i, d.History i → d.Rough (d.tailBefore i 0) → ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore i v) →
      ∀ i ≤ n, ∀ u ∈ Ioo (0:ℝ) 1,
      d.History i → d.MeanPrefix i u →
      let speed := s (i+1)-s i
      DifferentiableAt ℝ (piece (2*i) counterterm) u ∧
        |deriv (piece (2*i) counterterm) u-2*speed*piece (2*i) counterterm u| ≤ speed*(A*g^2) := by
  obtain ⟨B₁,hB₁,hOrd⟩ := exists_eventually_physicalTerminalOrdinaryContinuation_control hm hδ hδsmall
  obtain ⟨B₂,hB₂,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  let B₀ := max B₁ B₂
  refine ⟨B₀,hB₁.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  have hB := hB₁.trans ((le_max_left B₁ B₂).trans hBwidth)
  have hB' := (by norm_num : (0:ℝ) ≤ 16).trans hB
  have hBmass₀ := (inv_nonneg.mpr (discriminant_pos hStrength hCrit).le).trans hBmass.le
  obtain ⟨Z,hZ,hOrd⟩ := hOrd ((le_max_left B₁ B₂).trans hBwidth) φ W
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨A,hA,hDrift⟩ := exists_eventually_physicalMeanClock_uniform_drift hα hα' hStrength hm hBmass₀ hZ
  refine ⟨A,hA,?_⟩
  intro Aclip hAclip
  have hAband : 0 ≤ 2*A := by positivity
  obtain ⟨p,E,Y,D,K,hE,hY,hD,hK,hOrd⟩ := hOrd hAclip hAband
  have hDK : 0 ≤ D*K^2 := mul_nonneg hD (sq_nonneg _)
  have hSmall : Tendsto (fun ε ↦ Aclip*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul Aclip
  filter_upwards [hOrd,hGap ((le_max_right B₁ B₂).trans hBwidth) φ W hc ha hα hClamp.le hStep hSize strength,
    eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB' hStep,
    eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hB' hStep,
    hDrift hAband hDK p,hSmall.eventually_le_const (by norm_num : (0:ℝ) < 1/8)]
    with ε hOrd hGap hGeometry hClock hDrift hSmall
  intro r₀ S L g ζ hε counterterm hTerm tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump hr₀ n q s ξ hξ f d piece hz hzWeak hTail hWeakRate hRare hInitial hWeak i hi u hu
    hHistory hMean speed
  obtain ⟨hs,hZero,hEnd,hPrefix,hrEnd,_,hCut,hRatio⟩ := hClock hε
  have hsI := hs (Nat.le_succ i)
  by_cases hSpeed : speed = 0
  · exact physicalCountertermMeanPiece_even_drift_of_zero_speed P L m hm r₀ hClamp.le strength ε ξ hξ
      hi q s f counterterm u (A*g^2) hSpeed
  have hSpeed' : 0 < speed := lt_of_le_of_ne (sub_nonneg.mpr hsI) (Ne.symm hSpeed)
  let T := s i+speed*u
  have hT : T ∈ Ioo (s i) (s (i+1)) :=
    ⟨lt_add_of_pos_right _ (mul_pos hSpeed' hu.1),
      (add_lt_add_left (mul_lt_of_lt_one_right hSpeed' hu.2) _).trans_eq (by dsimp only [speed]; ring)⟩
  let r (v : ℝ) := Real.exp v*r₀
  let hr (v : ℝ) := mul_pos (Real.exp_pos v) hr₀
  let Q := physicalScreeningPrefixes q ⟨r₀,hr₀,B*r₀,δ⟩
  let init := clampedScreeningInitial hClamp.le strength ε counterterm ξ hξ
  let μ := physicalScreeningProductLaw P L (Q i)
  let raw := physicalScreeningOnProduct m hm init (Q i)
  let U := physicalScreeningValidOnProduct hm init (Q i)
  let θ := mul_pos hα (sq_pos_of_pos (hr T))
  let hT₀ := mul_pos hα (cutoffTime_pos hr₀ T)
  let rawV := ordinaryEffectivePath hm r₀ raw.operator T
  let V := ordinaryEffectivePath hm r₀ U.operator T
  have hQ : Q i = q ∘ Fin.castLE hi := physicalScreeningPrefixes_of_le q _ hi
  have hNext := physicalContinuationData_nextTail P L m hm hr₀ hα hClamp.le strength ε ξ hξ
    q s f hCut (2*A) tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump counterterm
  have hWeak' := d.weak_prefix_of_history hInitial hNext hWeak hHistory hu.2.le
  have hO := hOrd hε counterterm hTerm tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    hz hzWeak hTail hWeakRate hRare i hi u (Ioo_subset_Icc_self hu) hHistory hMean hWeak'
  have hb : ‖physicalArityFullMass μ θ rawV 2‖ ≤ Bmass*g^2 :=
    hO.1.le.trans (sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hBmass.le)
        (by norm_num)) (sq_nonneg _)))
  have hZ' : ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2)
      (physicalRelativeCumulant μ hT₀ (fun _ : Fin 2 ↦ rawV) coarseCovarianceOrder)) ≤
      Z*g^2*Real.exp (-2*T)+(D*K^2)*((1+Real.log L)^p)^2*g^4 := by
    have hh := hO.2.2.2.2.2.2
    change ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*cutoffTime r₀ T)
        (physicalRelativeCumulant μ hT₀ (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)) ≤
      Z*g^2*Real.exp (-2*T)+D*(K*(1+Real.log L)^p)^2*g^4 at hh
    have he := physicalRelativeCumulant_validEffectivePath P L (Q i) (r₀ := r₀) hm hT₀ init T coarseCovarianceOrder
    change physicalRelativeCumulant μ hT₀ (fun _ : Fin 2 ↦ V) coarseCovarianceOrder =
      physicalRelativeCumulant μ hT₀ (fun _ : Fin 2 ↦ rawV) coarseCovarianceOrder at he
    rw [he] at hh
    have hTime : α*cutoffTime r₀ T = α*(r T)^2 := congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ T)
    exact (le_of_eq (congrArg (fun τ ↦ ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal τ
      (physicalRelativeCumulant μ hT₀ (fun _ : Fin 2 ↦ rawV) coarseCovarianceOrder))) hTime.symm)).trans
      (hh.trans_eq (by ring))
  have hStart : 0 ≤ s i := hZero ▸ hs (Nat.zero_le i)
  have hEnd' : s (i+1) ≤ s (n+1) := hs (Nat.succ_le_succ hi)
  have hrEnd' : r (s (i+1)) ≤ terminalPhysicalRadius ε :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hEnd') hr₀.le).trans_eq hrEnd
  have hHalf := (hGeometry hε).2.2.1
  have hHalf' : (r (s (i+1)))^2 ≤ 1/2 := by
    have h := (pow_le_pow_left₀ (hr _).le hrEnd' 2)
    rw [← hrEnd,hEnd] at h
    exact h.trans hHalf
  have hEntry (ω : Ω × (Fin i → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm (hr (s i)) (3*δ) (U.operator ω) := by
    have hh := (hGap hε counterterm (hTerm.trans hSmall)).1 i hi ω
    have he : r (s i) = r ((i:ℝ)*Real.log a) := congrArg r (hPrefix i hi)
    exact (physicalScreeningGapAt_congr_radius hm he _).mpr hh
  have hAmean : |physicalNormalizedMean P L m hm r₀ hClamp.le strength ε ξ hξ (Q i) f (counterterm,T)| ≤
      (2*A)*g^2 := by
    rw [hQ,← physicalCountertermMeanPiece_even P L m hm r₀ hClamp.le strength ε ξ hξ hi q s f counterterm u]
    exact hMean.2 u ⟨hu.1.le,le_rfl⟩
  obtain ⟨slope,hDerv,hSlope⟩ := hDrift φ W hr₀ hε hClamp.le hδ θ counterterm (Q i)
    hHalf' (hRatio i hi) hEntry hrEnd' hStart T hT hAmean hb hZ'
  have hDerv' := hDerv
  have hSlope' := hSlope
  rw [hQ] at hDerv' hSlope'
  exact physicalCountertermMeanPiece_even_drift_of_physical P L m hm r₀ hClamp.le strength ε ξ hξ
    hi q s hsI f counterterm u slope (A*g^2) hDerv' hSlope'

end FixedMass
