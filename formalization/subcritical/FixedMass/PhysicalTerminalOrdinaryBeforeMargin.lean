import FixedMass.PhysicalTerminalOrdinaryMarginFirstExit
import FixedMass.PhysicalTerminalOrdinaryMarginHighZoom

/-! The three physical alternatives jointly supply the strict
pre-insertion ordinary estimate on the actual finite shooting clock. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalTerminalOrdinary_beforeMargin_uniform
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength Bmass z₁ M κ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4)
      (hA : 0 < A) (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hz₁ : 0 < z₁) (hz₁₁ : z₁ ≤ 1) (hk₀ : 1 ≤ k₀)
      (hM : 0 ≤ M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hTalenti : TalentiSharpSobolev4)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∃ Bbudget rateMax : ℝ, 0 < Bbudget ∧ 0 < rateMax ∧
    ∀ {S Aband K before tailRate : ℝ}, 0 ≤ S → 0 ≤ Aband → 1 ≤ K → 0 < before → before ≤ rateMax → 0 < tailRate →
    before*z₁^2 < d →
    (∀ v ∈ Icc (0:ℝ) (Bmass*strength^2),
      Real.sqrt (2*(((8/7:ℝ)^2)*before)*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) ∧
      Bbudget*Real.sqrt (2*(((8/7:ℝ)^2)*before)*v) < 1) →
    ∀ (tailConstant weakLower weakRate : ℝ → ℝ) (rareRate : ℝ → ℕ → ℝ)
      (momentBefore momentJump : ℝ → ℝ → ℕ → ℝ → Prop),
    let I (ε : ℝ) := { C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ S*(coupling strength ε)^2 }
    let ζ (ε : ℝ) := roughThreshold strength (logCutoff ε) k₀
    let n (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
    let q (ε : ℝ) (hε : 0 < ε) :=
      geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (mul_pos hc hε) ha B δ
    let s (ε : ℝ) := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
    let D (ε : ℝ) (p : I ε) := physicalContinuationData P (logCutoff ε) m hm
      (mul_pos hc p.2.1) hα hA.le strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      (q ε p.2.1) (s ε) (unitTorusConstantDomain : UnitTorusL2)
      Aband (tailConstant ε) (ζ ε) z₁ (weakLower ε) (weakRate ε) (rareRate ε)
      (momentBefore ε p.1) (momentJump ε p.1) p.1
    (∀ᶠ ε in cutoffFilter,
      weakLower ε ≤ K*ζ ε ∧ tailRate ≤ tailConstant ε ∧ tailRate ≤ weakRate ε ∧ ∀ j < n ε, d ≤ rareRate ε j) →
    (∀ᶠ ε in cutoffFilter, ∀ p : I ε,
      (D ε p).StrictRough ((D ε p).tailBefore 0 0) ∧
      ∀ j ≤ n ε, (D ε p).History j → (D ε p).Rough ((D ε p).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (D ε p).weakBefore j w) →
    ∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i ≤ n ε, (D ε p).History i → ∀ u ∈ Icc (0:ℝ) 1,
      (D ε p).MeanPrefix i u → (D ε p).weakBefore i u → (D ε p).momentsBefore i u →
      ∀ z ∈ Icc (D ε p).zMin (D ε p).zMax,
        (D ε p).tailBefore i u (7*z/8) < Real.exp (-(before*logCutoff ε*z^2)) := by
  obtain ⟨B₀,hB₀,hFirst⟩ := exists_eventually_physicalTerminalOrdinary_beforeMargin_of_highZoom_case_uniform hm hδ hδsmall
  obtain ⟨B₁,hB₁,hHigh⟩ := exists_physicalTerminalOrdinary_margin_no_highZoom_failure hm hδ hδsmall
  refine ⟨max B₀ B₁,hB₀.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass z₁ M κ k₀
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  obtain ⟨Bbudget₀,rateMax,hBbudget₀,hrateMax,hFirst⟩ := hFirst ((le_max_left _ _).trans hBwidth) φ W
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  obtain ⟨Bbudget₁,hBbudget₁,hHigh⟩ := hHigh ((le_max_right _ _).trans hBwidth) φ W
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  refine ⟨max Bbudget₀ Bbudget₁,rateMax,hBbudget₀.trans_le (le_max_left _ _),hrateMax,?_⟩
  intro S Aband K before tailRate hS hAband hK hBefore hRateCap hTailRate hRateRare hRateBudget
    tailConstant weakLower weakRate rareRate momentBefore momentJump I ζ n q s D hPar hEntry
  have hVar : strength^2 ∈ Icc (0:ℝ) (Bmass*strength^2) := by
    have h := (varianceFlow_bounds_on_unit_interval hStrength hCrit ⟨le_rfl,zero_le_one⟩).2
    rw [varianceFlow_initial,div_eq_inv_mul] at h
    exact ⟨sq_nonneg _,h.trans (mul_le_mul_of_nonneg_right hBmass.le (sq_nonneg _))⟩
  have hBudget₀ := (mul_le_mul_of_nonneg_right (le_max_left Bbudget₀ Bbudget₁) (Real.sqrt_nonneg _)).trans_lt
    (hRateBudget (strength^2) hVar).2
  have hBudget₁ (v : ℝ) (hv : v ∈ Icc (0:ℝ) (Bmass*strength^2)) :
      Real.sqrt (2*(((8/7:ℝ)^2)*before)*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) ∧
        Bbudget₁*Real.sqrt (2*(((8/7:ℝ)^2)*before)*v) < 1 :=
    ⟨(hRateBudget v hv).1, (mul_le_mul_of_nonneg_right (le_max_right Bbudget₀ Bbudget₁)
      (Real.sqrt_nonneg _)).trans_lt (hRateBudget v hv).2⟩
  refine hFirst hS hAband hK hBefore hRateCap hTailRate hRateRare (hRateBudget _ hVar).1 hBudget₀
    tailConstant weakLower weakRate rareRate momentBefore momentJump hPar hEntry ?_
  · intro ε j w t h hw ht hZoom hz hFraction
    let z (ε : ℝ) (j : Σ p : I ε, OrdinaryContinuationObservation (D ε p) (n ε)) := j.2.threshold
    let C (k : ℕ) := (j k).1.val
    let i (k : ℕ) := (j k).2.stage
    let u (k : ℕ) := (j k).2.time
    have hε (k : ℕ) : 0 < ε k := (h.2.1 k).1
    have hPar' : ∀ᶠ k in atTop, |C k| * (c*ε k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      ζ (ε k) ≤ ζ (ε k) ∧ z₁ ≤ z₁ ∧ weakLower (ε k) ≤ K*ζ (ε k) ∧ ζ (ε k) ≤ z (ε k) (j k) ∧
      tailRate ≤ tailConstant (ε k) ∧ tailRate ≤ weakRate (ε k) ∧ ∀ t < n (ε k), d ≤ rareRate (ε k) t := by
      filter_upwards [h.1.eventually hPar] with k hk
      exact ⟨(j k).1.2.2,le_rfl,le_rfl,hk.1,(j k).2.threshold_mem.1,hk.2⟩
    have hHistory : ∀ᶠ k in atTop,
      (D (ε k) (j k).1).StrictRough ((D (ε k) (j k).1).tailBefore 0 0) ∧
      (∀ t ≤ n (ε k), (D (ε k) (j k).1).History t →
        (D (ε k) (j k).1).Rough ((D (ε k) (j k).1).tailBefore t 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (D (ε k) (j k).1).weakBefore t w) ∧
      (D (ε k) (j k).1).History (i k) ∧ (D (ε k) (j k).1).MeanPrefix (i k) (u k) := by
      filter_upwards [h.1.eventually hEntry] with k hk
      exact ⟨(hk (j k).1).1,(hk (j k).1).2,(j k).2.history,(j k).2.meanPrefix⟩
    exact hHigh hS hAband hK hBefore hTailRate hRateRare hBudget₁ ε C u (fun k ↦ z (ε k) (j k)) i
      hε (fun k ↦ (h.2.1 k).2.1) h.1 (tailConstant ∘ ε) (ζ ∘ ε) (fun _ ↦ z₁)
      (weakLower ∘ ε) (weakRate ∘ ε) (rareRate ∘ ε)
      (fun k ↦ momentBefore (ε k) (C k)) (fun k ↦ momentJump (ε k) (C k))
      (fun k ↦ (j k).2.stage_le) (fun k ↦ (j k).2.time_mem) hPar' hHistory
      (.of_forall fun k ↦ (h.2.1 k).2.2.2.2) (.of_forall h.2.2) hw ht hZoom hz hFraction

end FixedMass

