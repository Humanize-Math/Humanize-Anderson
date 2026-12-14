import FixedMass.PhysicalTerminalReachedWindow
import FixedMass.PhysicalTerminalRareClockRange
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! A sequence of reached observations carries the actual geometric
clock window. Its usable weak threshold is separate from the threshold
stored in the continuation history. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_physicalTerminalOrdinaryWindow_of_continuation
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α A d strength S Aband z₁ K tailRate : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hA : 0 ≤ A)
      (hStep : a^2 ≤ 1+δ/2) (hSize : A*c^2 ≤ 1/8) (hStrength : 0 < strength)
      (hz₁ : 0 < z₁) (hK : 1 ≤ K),
    let H := (5/2)*B*(a/(a-1))+φ.radius/c
    0 ≤ H ∧ ∀ {I : Type*} {l : Filter I} (ε C u : I → ℝ) (i : I → ℕ)
      (hε : ∀ k, 0 < ε k) (hCutoff : Tendsto ε l cutoffFilter)
      (tailConstant zMin zMax weakLower weakRate : I → ℝ) (rareRate : I → ℕ → ℝ)
      (momentBefore momentJump : I → ℕ → ℝ → Prop),
    let L (k : I) := logCutoff (ε k)
    let ζ (k : I) := roughThreshold strength (L k) k₀
    let r₀ (k : I) := c*ε k
    let hr₀ (k : I) := mul_pos hc (hε k)
    let n (k : I) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : I) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : I) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : I) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    ∀ (hi : ∀ k, i k ≤ n k), (∀ k, u k ∈ Icc (0:ℝ) 1) →
    let T (k : I) := s k (i k)+(s k (i k+1)-s k (i k))*u k
    let U (k : I) := clampedScreeningInitial hA strength (ε k) (C k) (φ.sample W (ε k)) (φ.measurable_sample W (ε k))
    (∀ᶠ k in l, |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ k ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in l, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    ∀ᶠ k in l, PhysicalOrdinaryReachedWindow P hm (hr₀ k) hα (L k) δ a B H
      (ε k*φ.radius) tailRate d 1 (K*ζ k) z₁ (T k) (U k) (q k ∘ Fin.castLE (hi k)) ∧
      r₀ k*Real.exp (T k) ≤ terminalPhysicalRadius (ε k) ∧ 0 ≤ K*ζ k ∧ K*ζ k ≤ z₁ := by
  obtain ⟨B₀,hB₀,hWin⟩ := exists_eventually_physicalTerminalReachedWindow hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A d strength S Aband z₁ K tailRate k₀
    hc ha hα hA hStep hSize hStrength hz₁ hK H
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 16).trans (hB₀.trans hBwidth)
  obtain ⟨hH,hWin⟩ := hWin hBwidth φ W hc ha hα hA hStep hSize strength
  refine ⟨hH,?_⟩
  intro I l ε C u i hε hCutoff tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    L ζ r₀ hr₀ n q s data hi hu T U hPar hHistory
  have hL : Tendsto L l atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hζ : Tendsto ζ l (𝓝 0) := (tendsto_roughThreshold_atTop_zero strength k₀).comp hL
  have hCutSmall : Tendsto (fun k ↦ S*(coupling strength (ε k))^2) l (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (((coupling_tendsto_real_cutoff_zero strength).comp hCutoff).pow 2).const_mul S
  have hKζ : Tendsto (fun k ↦ K*ζ k) l (𝓝 0) := by simpa only [mul_zero] using hζ.const_mul K
  filter_upwards [hCutoff.eventually hWin,hPar,hHistory,hCutSmall.eventually_le_const (by norm_num : (0:ℝ)<1/8),
    hCutoff.eventually (eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hB hStep),
    hCutoff.eventually (eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep),
    hL.eventually_ge_atTop (1:ℝ),hKζ.eventually_le_const hz₁]
    with k hW hP hH' hs hG hGeom hLi hKCap
  obtain ⟨hCB,hMin,hZmax,hWeakLo,hTail,hWeakRate,hRare⟩ := hP
  have hζ₀ : 0 ≤ ζ k := by
    unfold ζ roughThreshold
    exact mul_nonneg (mul_nonneg hStrength.le (Real.rpow_nonneg (zero_le_one.trans hLi) _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hLi)) _)
  have hNext := physicalContinuationData_nextTail P (L k) m hm (hr₀ k) hα hA strength (ε k)
    (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k)
    (unitTorusConstantDomain : UnitTorusL2) ((hG (hε k)).2.2.2.2.2.2.1)
    Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
    (momentBefore k) (momentJump k) (C k)
  have hWeak : ∀ w ∈ Icc (0:ℝ) (u k), (data k).weakBefore (i k) w := fun w hw ↦
    hH'.2.1 (i k) (hi k) hH'.2.2.1 ((data k).rough_entry_of_history hH'.1 hNext hH'.2.2.1) w
      ⟨hw.1,hw.2.trans (hu k).2⟩
  refine ⟨?_,?_,mul_nonneg (zero_le_one.trans hK) hζ₀,hKCap⟩
  · exact hW (hε k) (C k) (hCB.trans hs) Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k)
      (rareRate k) (momentBefore k) (momentJump k) (i k) (hi k) (u k) (hu k)
      (hMin.trans (le_mul_of_one_le_left hζ₀ hK)) hKCap hZmax hWeakLo hTail hWeakRate
      (fun p hp ↦ hRare p (hp.trans_le (hi k))) hH'.2.2.1 hH'.2.2.2 hWeak
  · exact (physicalTerminalShootingClock_radius_brackets hc ha (hε k) (hGeom (hε k)).1 (hi k) (hu k)).2.2

end FixedMass

