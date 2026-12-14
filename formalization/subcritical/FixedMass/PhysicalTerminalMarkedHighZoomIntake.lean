import FixedMass.PhysicalMarkedHighZoomClock
import FixedMass.PhysicalTerminalMarkedActivation
import FixedMass.PhysicalTerminalOrdinaryWindowSequence

/-! A sequence of failed marked activation observations retains its
actual reached window, before the failing jump. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem physicalMarkedObservation_radius_eq {r₀ a rFinal B δ : ℝ} (hr : 0 < r₀) (ha : 1 < a)
    (j : Fin (screeningCount r₀ a rFinal)) :
    (geometricScreeningSteps hr ha B δ j).radius = r₀*Real.exp (physicalMarkedObservationTime a j.val) := by
  change r₀*a^(j.val+1) = r₀*Real.exp (physicalMarkedObservationTime a j.val)
  rw [physicalMarkedObservationTime,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans ha)]

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalMarked_highZoom_intake
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {strength ν c a α D Sclip Aband z₁ K tailRate rareFloor : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hD : 0 ≤ D)
      (hStep : a^2 ≤ 1+δ/2) (hSize : D*c^2 ≤ 1/8) (hStrength : 0 < strength)
      (hz₁ : 0 < z₁) (hK : 1 ≤ K)
      (tailConstant weakLower weakRate : ℝ → ℝ)
      (momentBefore momentJump : ℝ → ℝ → ℕ → ℝ → Prop),
    let I (ε : ℝ) := {C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ Sclip*(coupling strength ε)^2}
    let N (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
    let q (ε : ℝ) (hε : 0 < ε) :=
      geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (mul_pos hc hε) ha B δ
    let s (ε : ℝ) := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
    let data (ε : ℝ) (p : I ε) := physicalContinuationData P (logCutoff ε) m hm
      (mul_pos hc p.2.1) hα hD strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      (q ε p.2.1) (s ε) (unitTorusConstantDomain : UnitTorusL2) Aband (tailConstant ε)
      (roughThreshold strength (logCutoff ε) k₀) z₁ (weakLower ε) (weakRate ε)
      (physicalTerminalGeometricRareRate strength ν c a ε) (momentBefore ε p.1) (momentJump ε p.1) p.1
    let J (ε : ℝ) := Σ p : I ε, PhysicalMarkedContinuationObservation (data ε p) (N ε)
    ∀ (ε : ℕ → ℝ) (j : ∀ n, J (ε n)),
    let C (n : ℕ) := (j n).1.1
    let hε (n : ℕ) := (j n).1.2.1
    let i (n : ℕ) : Fin (N (ε n)) := ⟨(j n).2.stage,(j n).2.stage_lt⟩
    let qFull (n : ℕ) := q (ε n) (hε n)
    let U₀ (n : ℕ) := clampedScreeningInitial hD strength (ε n) (C n) (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let r (n : ℕ) := (qFull n (i n)).radius
    Tendsto ε atTop cutoffFilter → (∀ n, ε n < 1) →
    (∀ n, (data (ε n) (j n).1).rareBound (i n).val/2 < (data (ε n) (j n).1).activationProbability (i n).val) →
    (∀ᶠ n in atTop, weakLower (ε n) ≤ K*roughThreshold strength (logCutoff (ε n)) k₀ ∧
      tailRate ≤ tailConstant (ε n) ∧ tailRate ≤ weakRate (ε n) ∧
      ∀ p < N (ε n), rareFloor ≤ physicalTerminalGeometricRareRate strength ν c a (ε n) p) →
    (∀ᶠ n in atTop, let d := data (ε n) (j n).1;
      d.StrictRough (d.tailBefore 0 0) ∧
      ∀ p ≤ N (ε n), d.History p → d.Rough (d.tailBefore p 0) → ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore p v) →
    Tendsto (fun n ↦ ε n/r n) atTop (𝓝 (0:ℝ)) →
    ∃ f : PhysicalMarkedHighZoomClock c a α ε qFull i,
      (∀ n, PhysicalOrdinaryReachedWindow P hm (mul_pos hc (hε (f.θ n))) hα (logCutoff (ε (f.θ n))) δ a B
        ((5/2)*B*(a/(a-1))+φ.radius/c) (ε (f.θ n)*φ.radius) tailRate rareFloor 1
        (K*roughThreshold strength (logCutoff (ε (f.θ n))) k₀) z₁ (f.T n) (U₀ (f.θ n)) (f.qHead n)) ∧
      (∀ n, (f.scales.L n)⁻¹ = r (f.θ n)) ∧
      (∀ n, (data (ε (f.θ n)) (j (f.θ n)).1).rareBound (i (f.θ n)).val/2 <
        (data (ε (f.θ n)) (j (f.θ n)).1).activationProbability (i (f.θ n)).val) ∧
      (∀ᶠ n in atTop, c*ε (f.θ n) ≤ terminalPhysicalRadius (ε (f.θ n)) ∧
        terminalPhysicalRadius (ε (f.θ n)) ≤ 2 ∧ B*terminalPhysicalRadius (ε (f.θ n)) ≤ 8) := by
  obtain ⟨B₀,hB₀,hWindow⟩ := exists_eventually_physicalTerminalOrdinaryWindow_of_continuation hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W strength ν c a α D Sclip Aband z₁ K tailRate rareFloor k₀
    hc ha hα hD hStep hSize hStrength hz₁ hK tailConstant weakLower weakRate momentBefore momentJump
    I N q s data J ε j C hε i qFull U₀ r hCutoff _hε₁ hFail hPar hHistory hZoom
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 16).trans (hB₀.trans hBwidth)
  let L (n : ℕ) := logCutoff (ε n)
  let ζ (n : ℕ) := roughThreshold strength (L n) k₀
  let u (n : ℕ) : ℝ := 1
  let T (n : ℕ) := physicalMarkedObservationTime a (i n).val
  have hT : ∀ᶠ n in atTop, s (ε n) (i n).val+
      (s (ε n) ((i n).val+1)-s (ε n) (i n).val)*u n = T n := by
    filter_upwards [hCutoff.eventually (eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep)]
      with n hGeometry
    obtain ⟨_,_,_,_,_,_,_,_,_,hN,_⟩ := hGeometry (hε n)
    have hClock := physicalTerminalShootingClock_eq_at_prefix ha.le hN (i n).isLt
    change s (ε n) ((i n).val+1) = T n at hClock
    dsimp only [u]
    rw [mul_one,add_sub_cancel,hClock]
  have hR (n : ℕ) : r n = c*ε n*Real.exp (T n) := physicalMarkedObservation_radius_eq (mul_pos hc (hε n)) ha (i n)
  have hPar' : ∀ᶠ n in atTop, |C n| * (c*ε n)^2 ≤ Sclip*(coupling strength (ε n))^2 ∧
      ζ n ≤ ζ n ∧ z₁ ≤ z₁ ∧ weakLower (ε n) ≤ K*ζ n ∧ tailRate ≤ tailConstant (ε n) ∧
      tailRate ≤ weakRate (ε n) ∧ ∀ p < N (ε n), rareFloor ≤ physicalTerminalGeometricRareRate strength ν c a (ε n) p :=
    hPar.mono fun n hn ↦ ⟨(j n).1.2.2,le_rfl,le_rfl,hn⟩
  have hHistory' : ∀ᶠ n in atTop, let d := data (ε n) (j n).1;
      d.StrictRough (d.tailBefore 0 0) ∧
      (∀ p ≤ N (ε n), d.History p → d.Rough (d.tailBefore p 0) → ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore p v) ∧
      d.History (i n).val ∧ d.MeanPrefix (i n).val (u n) :=
    hHistory.mono fun n hn ↦ ⟨hn.1,hn.2,(j n).2.history,(j n).2.meanPrefix⟩
  obtain ⟨_,hW⟩ := hWindow hBwidth φ W (d := rareFloor) (S := Sclip) (Aband := Aband)
    (k₀ := k₀) (tailRate := tailRate) hc ha hα hD hStep hSize hStrength hz₁ hK
  have hWin := hW ε C u (fun n ↦ (i n).val) hε hCutoff (tailConstant ∘ ε) ζ (fun _ ↦ z₁)
    (weakLower ∘ ε) (weakRate ∘ ε) (fun n ↦ physicalTerminalGeometricRareRate strength ν c a (ε n))
    (fun n ↦ momentBefore (ε n) (C n)) (fun n ↦ momentJump (ε n) (C n))
    (fun n ↦ (i n).isLt.le) (fun _ ↦ ⟨zero_le_one,le_rfl⟩) hPar' hHistory'
  have hZoom' : Tendsto (fun n ↦ ε n/(c*ε n*Real.exp (T n))) atTop (𝓝 (0:ℝ)) :=
    hZoom.congr fun n ↦ congrArg (ε n/·) (hR n)
  have hWin' : ∀ᶠ n in atTop, PhysicalOrdinaryReachedWindow P hm (mul_pos hc (hε n)) hα (L n) δ a B
        ((5/2)*B*(a/(a-1))+φ.radius/c) (ε n*φ.radius) tailRate rareFloor 1
        (K*ζ n) z₁ (T n) (U₀ n) (qFull n ∘ Fin.castLE (i n).isLt.le) ∧
        c*ε n*Real.exp (T n) ≤ terminalPhysicalRadius (ε n) := by
    filter_upwards [hWin,hT] with n hh hEq
    rw [← hEq]
    exact ⟨hh.1,hh.2.1⟩
  obtain ⟨f,hf⟩ := exists_physicalMarked_highZoom_clock_of_reached_windows hm hα ha hc ε
    (fun n ↦ ε n*φ.radius) (fun n ↦ K*ζ n) hε hCutoff U₀ qFull i hWin' hZoom'
  refine ⟨f,hf,fun n ↦ (f.radius_eq n).trans (hR (f.θ n)).symm,fun n ↦ hFail (f.θ n),?_⟩
  have hBsmall : ∀ᶠ e in cutoffFilter, B*terminalPhysicalRadius e ≤ 8 := by
    have hh : Tendsto (fun e ↦ B*terminalPhysicalRadius e) cutoffFilter (𝓝 0) := by
      simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul B
    exact hh.eventually_le_const (by norm_num)
  filter_upwards [(hCutoff.comp f.strictMono.tendsto_atTop).eventually
    (eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep),
    (hCutoff.comp f.strictMono.tendsto_atTop).eventually hBsmall] with n hGeometry hSmall
  exact ⟨(hGeometry (hε (f.θ n))).1,(terminalPhysicalRadius_le_one _).trans (by norm_num),hSmall⟩

end FixedMass

