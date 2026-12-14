import FixedMass.PhysicalContinuationJumpFromMargin
import FixedMass.PhysicalTerminalScheduleGap
import FixedMass.PhysicalTerminalContinuationClockPrefix

/-! The partial insertion estimate on the actual finite shooting
schedule, with geometry and gap read from its physical prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalTerminalOrdinary_jumpStrict_from_margin
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength before rate z₁ Sclip : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hA : 0 ≤ A)
      (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d) (hStrength : 0 < strength)
      (hRate : 0 ≤ rate) (hBefore : rate < before) (hRateRare : rate*z₁^2 < d/2) (hk₀ : 1 ≤ k₀),
    ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let ζ := roughThreshold strength L k₀
      let r₀ := c*ε
      let R := terminalPhysicalRadius ε
      let S := terminalPhysicalClock c ε
      ∀ (hε : 0 < ε) (C : ℝ), |C| * r₀^2 ≤ Sclip*(coupling strength ε)^2 →
      let hr₀ := mul_pos hc hε
      let n := screeningCount r₀ a R
      let q := geometricScreeningSteps (rFinal := R) hr₀ ha B δ
      let s := physicalTerminalShootingClock a S
      ∀ (meanConstant weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let data := physicalContinuationData P L m hm hr₀ hα hA strength ε
        (φ.sample WN ε) (φ.measurable_sample WN ε) q s (unitTorusConstantDomain : UnitTorusL2)
        meanConstant rate ζ z₁ weakLower weakRate rareRate momentBefore momentJump C
      ∀ i < n, data.activationProbability i ≤ Real.exp (-(rareRate i*L)) → d ≤ rareRate i →
        (∀ z ∈ Icc ζ z₁, data.tailBefore i 1 (7*z/8) ≤ Real.exp (-(before*L*z^2))) →
        ∀ θ ≥ 0, data.StrictRough (data.tailDuringJump i θ) := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ WN c a α A d strength before rate z₁ Sclip k₀
    hc ha hα hA hStep hSize hd hStrength hRate hBefore hRateRare hk₀
  have hB := hB₀.trans hBwidth
  have hB' := (by norm_num : (0:ℝ) ≤ 16).trans hB
  have hClip : Tendsto (fun ε ↦ Sclip*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul Sclip
  filter_upwards [hGap hBwidth φ WN hc ha hα hA hStep hSize strength,
    eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB' hStep,
    eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hB' hStep,
    hClip.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    tendsto_logCutoff_atTop.eventually_ge_atTop (0:ℝ),
    tendsto_logCutoff_atTop.eventually (eventually_physicalContinuationData_jumpStrict_of_pre_margin
      hm hδ hα hB hd hStrength hRate hBefore hRateRare hk₀)]
    with ε hGap hGeometry hClock hClip hL₀ hJump
  intro L ζ r₀ R S hε C hC hr₀ n q s meanConstant weakLower weakRate rareRate momentBefore momentJump data
    i hi hActivation hRare hPre
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let r (v : ℝ) := Real.exp v*r₀
  let hr (v : ℝ) := mul_pos (Real.exp_pos v) hr₀
  let Q := physicalScreeningPrefixes q ⟨r₀,hr₀,B*r₀,δ⟩
  let init := clampedScreeningInitial hA strength ε C (φ.sample WN ε) (φ.measurable_sample WN ε)
  obtain ⟨_,_,hHalf,_,_,_,_,ht,_,hn,_,_,_,_,hRadius,hRatio,hGeom⟩ := hGeometry hε
  have hQ : Q (i+1) (Fin.last i) = q ⟨i,hi⟩ := by
    change physicalScreeningPrefixes q _ (i+1) (Fin.last i) = _
    rw [physicalScreeningPrefixes_of_le q _ hi]
    exact congrArg q (Fin.ext rfl)
  have he : (q ⟨i,hi⟩).radius = r (t (i+1)) := hQ.symm ▸ hRadius i hi
  have hR : (q ⟨i,hi⟩).radius ≤ R := by
    rw [he]
    have hT := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ht.monotone hi)) hr₀.le
    exact hT.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn) hr₀.le |>.trans_eq
      (terminalPhysicalClock_radius_eq hc hε))
  have hr₁ : (q ⟨i,hi⟩).radius ≤ 1 := by
    have hR₀ := terminalPhysicalRadius_pos ε
    change (Real.exp (terminalPhysicalClock c ε)*(c*ε))^2 ≤ 1/2 at hHalf
    rw [terminalPhysicalClock_radius_eq hc hε] at hHalf
    by_contra! h
    have := (sq_le_sq₀ hR₀.le zero_le_one).1 (hHalf.trans (by norm_num : (1:ℝ)/2 ≤ 1^2))
    exact (not_lt_of_ge (hR.trans this)) h
  have hAct : data.activationProbability i ≤ Real.exp (-(d*L)) :=
    hActivation.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hRare hL₀)))
  have hEntry := (hGap hε C (hC.trans hClip)).1 i hi.le
  have he₀ : Q i = q ∘ Fin.castLE hi.le := physicalScreeningPrefixes_of_le q _ hi.le
  change ∀ w, physicalScreeningGapAt m hm (hr (t i)) (3*δ)
    ((physicalScreeningValidOnProduct hm init (Q i)).operator w) at hEntry
  rw [he₀] at hEntry
  have hValid (w : Ω × (Fin i → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm (q ⟨i,hi⟩).radius_pos δ
        ((physicalScreeningValidOnProduct hm init (q ∘ Fin.castLE hi.le)).operator w) := by
    have hRle : r (t i) ≤ r (t (i+1)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ht.monotone (Nat.le_succ i))) hr₀.le
    have hRatio' : (r (t (i+1)))^2 ≤ (1+δ/2)*(r (t i))^2 := by
      have h := hRatio i hi.le
      change (r (if i=n then S else t (i+1)))^2 ≤ (1+δ/2)*(r (t i))^2 at h
      rwa [if_neg hi.ne] at h
    exact (physicalScreeningGapAt_congr_radius hm he _).mpr
      (physicalScreeningGapAt_between hm (hr (t i)) (hr (t (i+1))) hδ hRle hRatio' _ (hEntry w))
  have hCut : cutoffTime r₀ (s (i+1)) = (q ⟨i,hi⟩).radius^2 := (hClock hε).2.2.2.2.2.2.1 ⟨i,hi⟩
  have hJ := hGeom i hi
  change 2*Real.pi*(Q (i+1) (Fin.last i)).radius ≤ 1 ∧
    4*(α*(Q (i+1) (Fin.last i)).radius^2) ≤ 1 ∧
    (Q (i+1) (Fin.last i)).width = B*(Q (i+1) (Fin.last i)).radius ∧
    (Q (i+1) (Fin.last i)).width ≤ 8 ∧ 0 < (Q (i+1) (Fin.last i)).delta ∧ _ at hJ
  rw [hQ] at hJ
  exact hJump φ WN hA hε hr₀ C q s (unitTorusConstantDomain : UnitTorusL2)
    meanConstant ζ z₁ weakLower weakRate rareRate momentBefore momentJump le_rfl le_rfl i hi
    hr₁ hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1 hCut hAct hValid hPre

end FixedMass

