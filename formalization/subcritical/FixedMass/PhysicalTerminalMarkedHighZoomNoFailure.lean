import FixedMass.PhysicalTerminalMarkedHighZoomPacket
import FixedMass.PhysicalMarkedHighZoomFromPacket
import FixedMass.PhysicalMarkedEarlierGramFromHistory
import FixedMass.PhysicalTerminalMarkedRareEvent

/-! The exact high-zoom activation failure is impossible on the
same reached physical schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 9200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalMarked_highZoom_no_failure
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {strength ν c a α D Sclip Aband z₁ K tailRate rareFloor Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hα : 0 < α) (hα' : α ≤ 1/4) (hD : 0 < D)
      (hStep : a^2 ≤ 1+δ/2) (hSize : D*c^2 ≤ 1/8) (hStrength : 0 < strength)
      (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hν : 0 < ν) (hν' : ν ≤ 1) (hTalenti : TalentiSharpSobolev4)
      (hBudget : 6*δ*responseFlow strength 1 < 1-Real.sqrt (1-ν))
      (hRate : 0 < rareFloor) (hTailRate : 0 < tailRate) (hk₀ : 1 ≤ k₀)
      (hS : 0 ≤ Sclip) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hK : 1 ≤ K)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1))
      (tailConstant weakLower weakRate : ℝ → ℝ)
      (momentBefore momentJump : ℝ → ℝ → ℕ → ℝ → Prop),
    let I (ε : ℝ) := {C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ Sclip*(coupling strength ε)^2}
    let N (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
    let q (ε : ℝ) (hε : 0 < ε) :=
      geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (mul_pos hc hε) ha B δ
    let s (ε : ℝ) := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
    let data (ε : ℝ) (p : I ε) := physicalContinuationData P (logCutoff ε) m hm
      (mul_pos hc p.2.1) hα hD.le strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      (q ε p.2.1) (s ε) (unitTorusConstantDomain : UnitTorusL2) Aband (tailConstant ε)
      (roughThreshold strength (logCutoff ε) k₀) z₁ (weakLower ε) (weakRate ε)
      (physicalTerminalGeometricRareRate strength ν c a ε) (momentBefore ε p.1) (momentJump ε p.1) p.1
    let J (ε : ℝ) := Σ p : I ε, PhysicalMarkedContinuationObservation (data ε p) (N ε)
    ∀ (ε : ℕ → ℝ) (j : ∀ n, J (ε n)),
    let C (n : ℕ) := (j n).1.1
    let hε (n : ℕ) := (j n).1.2.1
    let i (n : ℕ) : Fin (N (ε n)) := ⟨(j n).2.stage,(j n).2.stage_lt⟩
    let qFull (n : ℕ) := q (ε n) (hε n)
    let U₀ (n : ℕ) := clampedScreeningInitial hD.le strength (ε n) (C n) (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let r (n : ℕ) := (qFull n (i n)).radius
    (hCutoff : Tendsto ε atTop cutoffFilter) → (hε₁ : ∀ n, ε n < 1) →
    (∀ n, (data (ε n) (j n).1).rareBound (i n).val/2 < (data (ε n) (j n).1).activationProbability (i n).val) →
    (∀ᶠ n in atTop, weakLower (ε n) ≤ K*roughThreshold strength (logCutoff (ε n)) k₀ ∧
      tailRate ≤ tailConstant (ε n) ∧ tailRate ≤ weakRate (ε n) ∧
      ∀ p < N (ε n), rareFloor ≤ physicalTerminalGeometricRareRate strength ν c a (ε n) p) →
    (∀ᶠ n in atTop, let d := data (ε n) (j n).1;
      d.StrictRough (d.tailBefore 0 0) ∧
      (∀ p < N (ε n), d.tailBefore (p+1) 0 = d.tailDuringJump p 1) ∧
      ∀ p ≤ N (ε n), d.History p → d.Rough (d.tailBefore p 0) → ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore p v) →
    Tendsto (fun n ↦ ε n/r n) atTop (𝓝 (0:ℝ)) →
    ∀ {tLim : ℝ}, tLim ∈ Icc 0 1 →
    Tendsto (fun n ↦ scaleFraction (ε n) c (r n)) atTop (𝓝 tLim) →
    False := by
  obtain ⟨Bpacket,hBpacket,hPacket⟩ := exists_physicalTerminalMarked_highZoom_packet hm hδ hδsmall
  obtain ⟨Bgram,hBgram,hGram⟩ := exists_physicalMarked_earlierGram_limits_of_history hm hδ hδsmall
  refine ⟨max Bpacket Bgram,hBpacket.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W strength ν c a α D Sclip Aband z₁ K tailRate rareFloor Bmass k₀
    hc ha ha' hα hα' hD hStep hSize hStrength hCrit hBmass hν hν' hTalenti hBudget hRate hTailRate hk₀
    hS hAband hz₁ hK e₃ e₄ tailConstant weakLower weakRate momentBefore momentJump I N q s data J
    ε j C hε i qFull U₀ r hCutoff hε₁ hFail hPar hHistory hZoom tLim htLim hFraction
  have hBpacket' : Bpacket ≤ B := (le_max_left _ _).trans hBwidth
  have hBgram' : Bgram ≤ B := (le_max_right _ _).trans hBwidth
  have hB : 16 ≤ B := hBpacket.trans hBpacket'
  obtain ⟨f,hWin,hRad,hFail',hGeom,hCov,A₀,D₀,hA₀,hD₀,hBands⟩ :=
    hPacket hBpacket' φ W hc ha hα hα' hD hStep hSize hStrength hCrit hBmass hRate hTailRate hk₀ hS hAband
      hz₁ hK e₃ e₄ tailConstant weakLower weakRate momentBefore momentJump ε j hCutoff hε₁ hFail hPar
      (hHistory.mono fun _ h ↦ ⟨h.1,h.2.2⟩) hZoom htLim hFraction
  have hθ := f.strictMono.tendsto_atTop
  let ε' := ε ∘ f.θ
  let C' := C ∘ f.θ
  let L (n : ℕ) := logCutoff (ε' n)
  let r₀ (n : ℕ) := c*ε' n
  let R (n : ℕ) := r₀ n*Real.exp (f.T n)
  let ζ (n : ℕ) := roughThreshold strength (L n) k₀
  let floor (n : ℕ) := K*ζ n
  let focus (n : ℕ) := i (f.θ n)
  let d (n : ℕ) := data (ε' n) (j (f.θ n)).1
  let rareRate (n : ℕ) := physicalTerminalGeometricRareRate strength ν c a (ε' n)
  have hα₁ : 2*α < 1 := by linarith only [hα']
  have hHeat : α*a^4 ≤ 1 := by
    have hδa : a^2 ≤ 9/8 := hStep.trans (by linarith only [hδsmall])
    have hh : a^4 ≤ (9/8:ℝ)^2 := by
      calc
        a^4 = (a^2)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg a) hδa 2
    exact ((mul_le_mul_of_nonneg_right hα' (by positivity : 0 ≤ a^4)).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))).trans (by norm_num)
  let H := (5/2)*B*(a/(a-1))+φ.radius/c
  have hH : 0 ≤ H := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 16).trans hB))
      (div_nonneg (zero_lt_one.trans ha).le (sub_nonneg.mpr ha.le))) (div_nonneg φ.radius_nonneg hc.le)
  have hCutoff' : Tendsto ε' atTop cutoffFilter := hCutoff.comp hθ
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff'
  have hR (n : ℕ) : (qFull (f.θ n) (focus n)).radius = R n :=
    physicalMarkedObservation_radius_eq (mul_pos hc (hε (f.θ n))) ha (focus n)
  have hFrac : Tendsto (fun n ↦ scaleFraction (ε' n) c ((qFull (f.θ n) (focus n)).radius)) atTop (𝓝 tLim) :=
    hFraction.comp hθ
  have hMicro : Tendsto (fun n ↦ r₀ n/R n) atTop (𝓝 (0:ℝ)) := by
    have h := ((hZoom.comp hθ).const_mul c).congr (fun n ↦ show c*(ε' n/r (f.θ n)) = r₀ n/R n by
      change c*(ε' n/(qFull (f.θ n) (focus n)).radius) = r₀ n/R n
      rw [hR]
      dsimp only [r₀]
      ring)
    simpa only [mul_zero] using h
  have hFloorLim : Tendsto floor atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using ((tendsto_roughThreshold_atTop_zero strength k₀).comp hL).const_mul K
  have hFloor : ∀ᶠ n in atTop, 0 ≤ floor n ∧ floor n ≤ roughThreshold strength (L n) (k₀+1) ∧
      roughThreshold strength (L n) (k₀+1) ≤ z₁ := by
    filter_upwards [hL.eventually_ge_atTop (1:ℝ),
      hCutoff'.eventually (eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ K k₀)]
      with n hLn hn
    have hζ : 0 ≤ ζ n := by
      unfold ζ roughThreshold
      exact mul_nonneg (mul_nonneg hStrength.le (Real.rpow_nonneg (zero_le_one.trans hLn) _))
        (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hLn)) _)
    exact ⟨mul_nonneg (zero_le_one.trans hK) hζ,hn.2.1,hn.2.2⟩
  have hCB : ∀ᶠ n in atTop, |C' n| * (r₀ n)^2 ≤ 1/8 ∧
      |C' n| * (r₀ n)^2 ≤ Sclip*(coupling strength (ε' n))^2 := by
    have hSmall : Tendsto (fun n ↦ Sclip*(coupling strength (ε' n))^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
        (((coupling_tendsto_real_cutoff_zero strength).comp hCutoff').pow 2).const_mul Sclip
    filter_upwards [hSmall.eventually_le_const (by norm_num : (0:ℝ)<1/8)] with n hn
    exact ⟨(j (f.θ n)).1.2.2.trans hn,(j (f.θ n)).1.2.2⟩
  have hHistory' : ∀ᶠ n in atTop, |C' n| * (r₀ n)^2 ≤ Sclip*(coupling strength (ε' n))^2 ∧
      ζ n ≤ ζ n ∧ z₁ ≤ z₁ ∧ weakLower (ε' n) ≤ K*ζ n ∧ tailRate ≤ tailConstant (ε' n) ∧
      tailRate ≤ weakRate (ε' n) ∧ (∀ p < N (ε' n), rareFloor ≤ rareRate n p) ∧
      (d n).StrictRough ((d n).tailBefore 0 0) ∧
      (∀ p < N (ε' n), (d n).tailBefore (p+1) 0 = (d n).tailDuringJump p 1) ∧
      (∀ p ≤ N (ε' n), (d n).History p → (d n).Rough ((d n).tailBefore p 0) →
        ∀ v ∈ Icc (0:ℝ) 1, (d n).weakBefore p v) ∧
      (d n).History (focus n).val ∧ (d n).MeanPrefix (focus n).val 1 := by
    filter_upwards [hθ.eventually hPar,hθ.eventually hHistory] with n hp hh
    exact ⟨(j (f.θ n)).1.2.2,le_rfl,le_rfl,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,
      hh.1,hh.2.1,hh.2.2,(j (f.θ n)).2.history,(j (f.θ n)).2.meanPrefix⟩
  obtain ⟨hScalar,hProj⟩ := hGram hBgram' φ W (K := K) hc ha hα hα' hD hStep hSize hRate hTailRate hStrength hCrit
    hBmass hS hAband hz₁ hk₀ htLim.2 e₃ e₄ ε' C' (fun n ↦ hε (f.θ n)) hCutoff'
    (fun n ↦ (focus n).val) (fun n ↦ (focus n).isLt) f.scales.τ f.stop f.scales.hτ₀
    (tailConstant ∘ ε') ζ (fun _ ↦ z₁) (weakLower ∘ ε') (weakRate ∘ ε') rareRate
    (fun n ↦ momentBefore (ε' n) (C' n)) (fun n ↦ momentJump (ε' n) (C' n))
    (fun j hj n ↦ if_neg hj.ne') (fun j _ n ↦ f.cutoff_at_cut j n) hFrac hHistory'
  have hEraw := eventually_measure_physicalTerminalMarkedActivation_ge_of_half_failure φ W hm hStrength hCrit
    (B := B) (δ := δ) (ν := ν) (Aband := Aband) (z₁ := z₁) (k₀ := k₀)
    hc ha hα hD.le htLim.2 ε' C' (fun n ↦ hε (f.θ n)) focus (tailConstant ∘ ε') (weakLower ∘ ε') (weakRate ∘ ε')
    (fun n ↦ momentBefore (ε' n) (C' n)) (fun n ↦ momentJump (ε' n) (C' n))
    hCutoff' hFrac (.of_forall hFail')
  obtain ⟨Dprobe⟩ := exists_rareWeightedProbeFamily
  exact physicalMarked_highZoom_contradiction_of_reached_packet hm hδ hδsmall hα hα₁ hc hTailRate hz₁ hStrength hCrit
    hH hB hRate ha ha' hHeat hD hSize hS (Nat.succ_le_succ (Nat.zero_le k₀)) hν hν' htLim
    (barη := 1/2) (by norm_num) (by norm_num) hTalenti hBudget φ W Dprobe ε C hε hε₁ hCutoff i f floor
    hWin hR hGeom hMicro hFloorLim hFloor hCB (by simpa only [neg_mul,Nat.sub_zero,Function.comp_apply] using hEraw) hCov
    (fun k _ ↦ ⟨A₀,D₀,hA₀,hD₀,hBands.mono fun n hn ↦ hn k⟩) hScalar hProj

end FixedMass

