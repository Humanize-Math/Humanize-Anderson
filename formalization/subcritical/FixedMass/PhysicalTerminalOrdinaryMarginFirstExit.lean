import FixedMass.PhysicalTerminalOrdinaryMarginLowZoom

/-! Compact classification on the actual reached stage of the terminal
continuation. The high-zoom sequence estimate uses the same observables
and the same selected physical prefix as the other two cases. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 7400000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalTerminalOrdinary_beforeMargin_of_highZoom_case_uniform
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
    Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) ≤ min M ((1-κ)*Real.sqrt sobolevSq) →
    Bbudget*Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) < 1 →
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
    let r (ε : ℝ) (_ : I ε) (i : ℕ) (u : ℝ) := c*ε*Real.exp (s ε i+(s ε (i+1)-s ε i)*u)
    let J (ε : ℝ) := Σ p : I ε, OrdinaryContinuationObservation (D ε p) (n ε)
    let radius (ε : ℝ) (j : J ε) := r ε j.1 j.2.stage j.2.time
    let z (ε : ℝ) (j : J ε) := j.2.threshold
    let Fail (ε : ℕ → ℝ) (j : ∀ k, J (ε k)) :=
      Tendsto ε atTop cutoffFilter ∧
      (∀ k, 0 < ε k ∧ ε k < 1 ∧ c*ε k ≤ radius (ε k) (j k) ∧ 0 < z (ε k) (j k) ∧ z (ε k) (j k) ≤ z₁) ∧
      (∀ k, Real.exp (-(before*logCutoff (ε k)*(z (ε k) (j k))^2)) ≤
        (D (ε k) (j k).1).tailBefore (j k).2.stage (j k).2.time (7*z (ε k) (j k)/8))
    (∀ᶠ ε in cutoffFilter,
      weakLower ε ≤ K*ζ ε ∧ tailRate ≤ tailConstant ε ∧ tailRate ≤ weakRate ε ∧ ∀ j < n ε, d ≤ rareRate ε j) →
    (∀ᶠ ε in cutoffFilter, ∀ p : I ε,
      (D ε p).StrictRough ((D ε p).tailBefore 0 0) ∧
      ∀ j ≤ n ε, (D ε p).History j → (D ε p).Rough ((D ε p).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (D ε p).weakBefore j w) →
    (∀ ε j {w t : ℝ}, Fail ε j → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun k ↦ ε k/radius (ε k) (j k)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun k ↦ z (ε k) (j k)) atTop (𝓝 w) →
      Tendsto (fun k ↦ scaleFraction (ε k) c (radius (ε k) (j k))) atTop (𝓝 t) → False) →
    ∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i ≤ n ε, (D ε p).History i → ∀ u ∈ Icc (0:ℝ) 1,
      (D ε p).MeanPrefix i u → (D ε p).weakBefore i u → (D ε p).momentsBefore i u →
      ∀ z ∈ Icc (D ε p).zMin (D ε p).zMax,
        (D ε p).tailBefore i u (7*z/8) < Real.exp (-(before*logCutoff ε*z^2)) := by
  obtain ⟨B₀,hB₀,hLow⟩ := exists_physicalTerminalOrdinary_margin_no_lowZoom_failure_uniform hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass z₁ M κ k₀
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  obtain ⟨Bbudget,rateMax,hBbudget,hrateMax,hLow⟩ := hLow hBwidth φ W hc ha ha' hα hα' hA hStep hSize hd
    hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  refine ⟨Bbudget,rateMax,hBbudget,hrateMax,?_⟩
  intro S Aband K before tailRate hS hAband hK hBefore hRateCap hTailRate hRateRare hSob hBudget
    tailConstant weakLower weakRate rareRate momentBefore momentJump I ζ n q s D r J radius z Fail hPar hEntry hHigh
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 16).trans (hB₀.trans hBwidth)
  have hζ (ε : ℝ) (hL : 1 ≤ logCutoff ε) : 0 < ζ ε := by
    unfold ζ roughThreshold
    exact mul_pos (mul_pos hStrength (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _))
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.log_nonneg hL))) _)
  have hActual : ∀ᶠ ε in cutoffFilter, ∀ p : I ε,
      0<ε ∧ ε<1 ∧ 0 < (D ε p).zMin ∧ (D ε p).zMax ≤ z₁ ∧
      ∀ i ≤ n ε, ∀ u ∈ Icc (0:ℝ) 1, c*ε ≤ r ε p i u := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
      tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ),
      eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep] with ε hε hL hGeom p
    refine ⟨hε.1,hε.2,hζ ε hL,le_rfl,?_⟩
    intro i hi u hu
    exact (le_mul_of_one_le_right (mul_pos hc hε.1).le (one_le_pow₀ ha.le)).trans
      (physicalTerminalShootingClock_radius_brackets hc ha hε.1 (hGeom hε.1).1 hi hu).1
  have hNoLow (ε : ℕ → ℝ) (j : ∀ k, J (ε k)) (h : Fail ε j) :
      (Tendsto (fun k ↦ z (ε k) (j k)) atTop (𝓝[>] (0:ℝ)) → False) ∧
      ∀ {s₀ w : ℝ}, 0 < s₀ → w ∈ Ioc 0 z₁ →
        Tendsto (fun k ↦ ε k/radius (ε k) (j k)) atTop (𝓝 s₀) →
        Tendsto (fun k ↦ z (ε k) (j k)) atTop (𝓝 w) → False := by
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
    exact hLow hS hAband hK hBefore hRateCap hTailRate hRateRare hSob hBudget ε C u (fun k ↦ z (ε k) (j k)) i
      hε (fun k ↦ (h.2.1 k).2.1) h.1 (tailConstant ∘ ε) (ζ ∘ ε) (fun _ ↦ z₁)
      (weakLower ∘ ε) (weakRate ∘ ε) (rareRate ∘ ε)
      (fun k ↦ momentBefore (ε k) (C k)) (fun k ↦ momentJump (ε k) (C k))
      (fun k ↦ (j k).2.stage_le) (fun k ↦ (j k).2.time_mem) hPar' hHistory
      (.of_forall fun k ↦ (h.2.1 k).2.2.2.2) (.of_forall h.2.2)
  exact eventually_physicalOrdinary_observedTail_with_rate_of_three_sequence_cases D (fun ε _ ↦ n ε) r
    (fun z ↦ 7*z/8) hc hActual
    (fun ε j h hz ↦ (hNoLow ε j h).1 hz)
    (fun ε j {s₀ w t} h hs hw _ hZoom hz _ ↦ (hNoLow ε j h).2 hs hw hZoom hz)
    hHigh

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalTerminalOrdinary_beforeMargin_of_highZoom_case
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength Bmass S Aband z₁ M κ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4)
      (hA : 0 < A) (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hd : 0 < d)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hS : 0 ≤ S) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hz₁₁ : z₁ ≤ 1) (hk₀ : 1 ≤ k₀)
      (hM : 0 ≤ M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hTalenti : TalentiSharpSobolev4)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
    ∃ Bbudget rateMax : ℝ, 0 < Bbudget ∧ 0 < rateMax ∧
    ∀ {K before tailRate : ℝ}, 1 ≤ K → 0 < before → before ≤ rateMax → 0 < tailRate →
    before*z₁^2 < d →
    Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) ≤ min M ((1-κ)*Real.sqrt sobolevSq) →
    Bbudget*Real.sqrt (2*(((8/7:ℝ)^2)*before)*strength^2) < 1 →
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
    let r (ε : ℝ) (_ : I ε) (i : ℕ) (u : ℝ) := c*ε*Real.exp (s ε i+(s ε (i+1)-s ε i)*u)
    let J (ε : ℝ) := Σ p : I ε, OrdinaryContinuationObservation (D ε p) (n ε)
    let radius (ε : ℝ) (j : J ε) := r ε j.1 j.2.stage j.2.time
    let z (ε : ℝ) (j : J ε) := j.2.threshold
    let Fail (ε : ℕ → ℝ) (j : ∀ k, J (ε k)) :=
      Tendsto ε atTop cutoffFilter ∧
      (∀ k, 0 < ε k ∧ ε k < 1 ∧ c*ε k ≤ radius (ε k) (j k) ∧ 0 < z (ε k) (j k) ∧ z (ε k) (j k) ≤ z₁) ∧
      (∀ k, Real.exp (-(before*logCutoff (ε k)*(z (ε k) (j k))^2)) ≤
        (D (ε k) (j k).1).tailBefore (j k).2.stage (j k).2.time (7*z (ε k) (j k)/8))
    (∀ᶠ ε in cutoffFilter,
      weakLower ε ≤ K*ζ ε ∧ tailRate ≤ tailConstant ε ∧ tailRate ≤ weakRate ε ∧ ∀ j < n ε, d ≤ rareRate ε j) →
    (∀ᶠ ε in cutoffFilter, ∀ p : I ε,
      (D ε p).StrictRough ((D ε p).tailBefore 0 0) ∧
      ∀ j ≤ n ε, (D ε p).History j → (D ε p).Rough ((D ε p).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (D ε p).weakBefore j w) →
    (∀ ε j {w t : ℝ}, Fail ε j → w ∈ Ioc 0 z₁ → t ∈ Icc 0 1 →
      Tendsto (fun k ↦ ε k/radius (ε k) (j k)) atTop (𝓝 (0:ℝ)) →
      Tendsto (fun k ↦ z (ε k) (j k)) atTop (𝓝 w) →
      Tendsto (fun k ↦ scaleFraction (ε k) c (radius (ε k) (j k))) atTop (𝓝 t) → False) →
    ∀ᶠ ε in cutoffFilter, ∀ p : I ε, ∀ i ≤ n ε, (D ε p).History i → ∀ u ∈ Icc (0:ℝ) 1,
      (D ε p).MeanPrefix i u → (D ε p).weakBefore i u → (D ε p).momentsBefore i u →
      ∀ z ∈ Icc (D ε p).zMin (D ε p).zMax,
        (D ε p).tailBefore i u (7*z/8) < Real.exp (-(before*logCutoff ε*z^2)) := by
  obtain ⟨B₀,hB₀,hBound⟩ := exists_eventually_physicalTerminalOrdinary_beforeMargin_of_highZoom_case_uniform hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength Bmass S Aband z₁ M κ k₀
    hc ha ha' hα hα' hA hStep hSize hd hStrength hCrit hBmass hS hAband hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  obtain ⟨Bbudget,cap,hBbudget,hcap,hApply⟩ := hBound hBwidth φ W hc ha ha' hα hα' hA hStep hSize hd
    hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  exact ⟨Bbudget,cap,hBbudget,hcap,fun {K before tailRate} ↦
    hApply (K := K) (before := before) (tailRate := tailRate) hS hAband⟩

end FixedMass

