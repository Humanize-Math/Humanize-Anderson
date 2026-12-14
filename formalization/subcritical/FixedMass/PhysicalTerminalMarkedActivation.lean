import FixedMass.PhysicalMarkedActivationContinuation
import FixedMass.PhysicalTerminalShootingClock
import FixedMass.PhysicalTerminalGeometricBudget

/-! A marked failure on the finite shooting schedule keeps the actual
reached history and candidate stage in the high-zoom subsequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure PhysicalMarkedContinuationObservation (d : ContinuationData) (n : ℕ) where
  stage : ℕ
  stage_lt : stage < n
  history : d.History stage
  meanPrefix : d.MeanPrefix stage 1
  weak : d.weakBefore stage 1

private theorem logCutoff_exp_neg (L : ℝ) : logCutoff (Real.exp (-L)) = L := by
  rw [logCutoff,one_div,← Real.exp_neg,neg_neg,Real.log_exp]

private theorem tendsto_exp_neg_cutoff : Tendsto (fun L : ℝ ↦ Real.exp (-L)) atTop cutoffFilter :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
    .of_forall fun L ↦ Real.exp_pos (-L)⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3400 in
theorem exists_eventually_physicalTerminalMarked_activation_half_of_highZoom
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength ν m δ : ℝ} (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1) (hm : 0 < m) (hδ : 0 < δ)
    (hBudget : 6*δ < 1-Real.sqrt (1-ν)) :
    ∃ D₀ > 0, ∀ {D B c a α Sclip Aband z₁ : ℝ} (hDwidth : D₀ ≤ D) (hD : 0 ≤ D)
      (hc : 0 < c) (ha : 1 < a) (hB : 0 < B) (hα : 0 < α) {k₀ : ℕ},
      ∀ (tailConstant weakLower weakRate : ℝ → ℝ)
        (momentBefore momentJump : ℝ → ℝ → ℕ → ℝ → Prop),
      let I (ε : ℝ) := {C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ Sclip*(coupling strength ε)^2}
      let n (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) (hε : 0 < ε) :=
        geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (mul_pos hc hε) ha B δ
      let s (ε : ℝ) := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let D' (ε : ℝ) (p : I ε) := physicalContinuationData P (logCutoff ε) m hm
        (mul_pos hc p.2.1) hα hD strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        (q ε p.2.1) (s ε) (unitTorusConstantDomain : UnitTorusL2) Aband (tailConstant ε)
        (roughThreshold strength (logCutoff ε) k₀) z₁ (weakLower ε) (weakRate ε)
        (physicalTerminalGeometricRareRate strength ν c a ε) (momentBefore ε p.1) (momentJump ε p.1) p.1
      let J (ε : ℝ) := Σ p : I ε, PhysicalMarkedContinuationObservation (D' ε p) (n ε)
      let radius (ε : ℝ) (j : J ε) := (q ε j.1.2.1 ⟨j.2.stage,j.2.stage_lt⟩).radius
      let Fail (ε : ℕ → ℝ) (j : ∀ i, J (ε i)) :=
        Tendsto ε atTop cutoffFilter ∧ (∀ i, ε i < 1) ∧
        (∀ i, (D' (ε i) (j i).1).rareBound (j i).2.stage/2 < (D' (ε i) (j i).1).activationProbability (j i).2.stage)
      (∀ ε j {t : ℝ}, Fail ε j → t ∈ Icc 0 1 →
        Tendsto (fun i ↦ ε i/radius (ε i) (j i)) atTop (𝓝 (0:ℝ)) →
        Tendsto (fun i ↦ scaleFraction (ε i) c (radius (ε i) (j i))) atTop (𝓝 t) → False) →
      ∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i < n ε,
        (D' ε p).History i → (D' ε p).MeanPrefix i 1 → (D' ε p).weakBefore i 1 →
        (D' ε p).activationProbability i ≤ (D' ε p).rareBound i/2 := by
  obtain ⟨D₀,hD₀,hActivation⟩ := exists_eventually_physicalMarked_activation_half_of_highZoom_uniform
    hTalenti φ W hStrength hCrit hν hν' hm hδ hBudget
  refine ⟨D₀,hD₀,?_⟩
  intro D B c a α Sclip Aband z₁ hDwidth hD hc ha hB hα k₀ tailConstant weakLower weakRate momentBefore momentJump
    I n q s D' J radius Fail hHigh
  let e (L : ℝ) := Real.exp (-L)
  let ce (L : ℝ) (j : J (e L)) := j.1.val
  let N (L : ℝ) (j : J (e L)) := j.2.stage
  let Q (L : ℝ) (j : J (e L)) := physicalStagePrefix (q (e L) j.1.2.1) ⟨j.2.stage,j.2.stage_lt⟩
  let hA (L : ℝ) (j : J (e L)) := (D' (e L) j.1).activationProbability j.2.stage
  let hR (L : ℝ) (j : J (e L)) := (D' (e L) j.1).rareBound j.2.stage/2
  have hQ (L : ℝ) (j : J (e L)) : Q L j (Fin.last (N L j)) = q (e L) j.1.2.1 ⟨j.2.stage,j.2.stage_lt⟩ :=
    congrArg (q (e L) j.1.2.1) (Fin.ext rfl)
  have hAct (L : ℝ) (j : J (e L)) :
      physicalContinuationActivationProbability P L m hm
        (clampedScreeningInitial hD strength (e L) (ce L j) (φ.sample W (e L)) (φ.measurable_sample W (e L)))
        (Q L j) = hA L j := by
    let F (ell : ℝ) := physicalContinuationActivationProbability P ell m hm
      (clampedScreeningInitial hD strength (e L) (ce L j) (φ.sample W (e L)) (φ.measurable_sample W (e L))) (Q L j)
    have hDef : hA L j = F (logCutoff (e L)) := dif_pos j.2.stage_lt
    exact (congrArg F (logCutoff_exp_neg L).symm).trans hDef.symm
  have hRate (L : ℝ) (j : J (e L)) :
      (1/2)*Real.exp (-(ldBudget strength ν (scaleFraction (e L) c (radius (e L) j))*L)) = hR L j := by
    change (1/2)*Real.exp (-(ldBudget strength ν (scaleFraction (e L) c (radius (e L) j))*L)) =
      Real.exp (-physicalTerminalGeometricRareRate strength ν c a (e L) j.2.stage*logCutoff (e L))/2
    rw [physicalTerminalGeometricRareRate_eq_stage (B := B) (δ := δ) (mul_pos hc j.1.2.1) ha
      ⟨j.2.stage,j.2.stage_lt⟩,show logCutoff (e L) = L from logCutoff_exp_neg L]
    unfold radius
    rw [neg_mul]
    ring
  have hGeom : ∀ᶠ L in atTop, ∀ j : J (e L),
      PhysicalMarkedActivationGeometry (e L) (radius (e L) j) L (ce L j) c (B/2) δ strength Sclip (Q L j) := by
    filter_upwards [tendsto_exp_neg_cutoff.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)),
      tendsto_exp_neg_cutoff.eventually (eventually_terminalPhysicalClock_mem hc)] with L hε hClock j
    have hlo := geometricScreeningSteps_radius_lower (mul_pos hc j.1.2.1) ha
      (B := B) (δ := δ) ⟨j.2.stage,j.2.stage_lt⟩
    have hR₀ : c*e L ≤ terminalPhysicalRadius (e L) := by
      rw [← terminalPhysicalClock_radius_eq hc j.1.2.1]
      exact le_mul_of_one_le_left (mul_pos hc j.1.2.1).le (Real.one_le_exp_iff.mpr hClock.1)
    have hhi := geometricScreeningSteps_radius_upper (mul_pos hc j.1.2.1) ha
      (B := B) (δ := δ) hR₀ ⟨j.2.stage,j.2.stage_lt⟩
    refine ⟨(logCutoff_exp_neg L).symm,j.1.2.1,hε.2,hlo,hhi.trans (terminalPhysicalRadius_le_one _),?_,?_,?_,?_⟩
    · rw [mul_comm]
      exact j.1.2.2
    · exact congrArg ScreeningRadius.radius (hQ L j)
    · rw [hQ]
      change B*(radius (e L) j) = 2*(B/2)*(radius (e L) j)
      ring
    · rw [hQ]
      rfl
  have hAtTop : ∀ᶠ L in atTop, ∀ j : J (e L), hA L j ≤ hR L j := by
    have h := hActivation (A := Sclip) hDwidth hD hc (half_pos hB)
      (fun L _ ↦ e L) (fun L ↦ radius (e L)) ce N Q hGeom
    have hResult := h (fun L j t hL hG hRatio ht hT hBad ↦ by
      have hE : Tendsto (e ∘ L) atTop cutoffFilter := tendsto_exp_neg_cutoff.comp hL
      have hFail : Fail (e ∘ L) j := by
        refine ⟨hE,fun i ↦ (hG i).cutoff_lt_one,?_⟩
        intro i
        change hR (L i) (j i) < hA (L i) (j i)
        rw [← hRate (L i) (j i),← hAct (L i) (j i)]
        exact hBad i
      exact hHigh (e ∘ L) j hFail ht hRatio hT)
    refine hResult.mono fun L hL j ↦ ?_
    rw [← hAct L j,← hRate L j]
    exact hL j
  let good (ε : ℝ) := ∀ j : J ε, (D' ε j.1).activationProbability j.2.stage ≤ (D' ε j.1).rareBound j.2.stage/2
  have hGood : ∀ᶠ L in atTop, good (e L) := hAtTop
  filter_upwards [tendsto_logCutoff_atTop.eventually hGood,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hGood hε
  have h : good ε := (exp_neg_logCutoff hε) ▸ hGood
  intro p i hi hHistory hMean hWeak
  exact h ⟨p,⟨i,hi,hHistory,hMean,hWeak⟩⟩

end FixedMass
