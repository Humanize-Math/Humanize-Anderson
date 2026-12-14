import FixedMass.PhysicalMarkedScheduleHighClosure
import FixedMass.PhysicalMarkedReachedGram
import FixedMass.PhysicalMarkedHighZoomRoughWindows
import FixedMass.PhysicalMarkedFullReachedReadout
import FixedMass.PhysicalMarkedIndexedOrdinaryProfiles
import FixedMass.PhysicalOrdinaryHighZoomStop

/-! The reached pre-jump packet closes the marked high-zoom contradiction
with the actual Gaussian profile, marked Gram, and geometric sample. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedHighZoomPacketUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 9200000 in
set_option maxRecDepth 3500 in
theorem physicalMarked_highZoom_contradiction_of_reached_packet
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c rate z₁ strength H B rareRate a Bclamp Sclip ν tLim barη : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hRate : 0 < rate) (hz₁ : 0 < z₁) (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (hH : 0 ≤ H) (hB : 16 ≤ B)
    (hRareRate : 0 < rareRate) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hHeat : α*a^4 ≤ 1) (hClamp : 0 < Bclamp) (hSize : Bclamp*c^2 ≤ 1/8)
    (hSclip : 0 ≤ Sclip) (hk₀ : 1 ≤ k₀) (hν : 0 < ν) (hν' : ν ≤ 1) (htLim : tLim ∈ Icc 0 1)
    (hBar₀ : 0 < barη) (hBar : barη ≤ 1) (hTalenti : TalentiSharpSobolev4)
    (hBudget : 6*δ*responseFlow strength 1 < 1-Real.sqrt (1-ν))
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (D : RareWeightedProbeFamily)
    (ε C₀ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1) (hCutoff : Tendsto ε atTop cutoffFilter)
    (focus : ∀ n, Fin (screeningCount (c*ε n) a (terminalPhysicalRadius (ε n)))) :
    let q n := geometricScreeningSteps (mul_pos hc (hε n)) ha (rFinal := terminalPhysicalRadius (ε n)) B δ
    ∀ (f : PhysicalMarkedHighZoomClock c a α ε q focus) (floor : ℕ → ℝ),
    let d := f.scales
    let ε' := ε ∘ f.θ
    let hε' n := hε (f.θ n)
    let L (n : ℕ) := logCutoff (ε' n)
    let r₀ (n : ℕ) := c*ε' n
    let hr₀ n := mul_pos hc (hε' n)
    let R n := r₀ n*Real.exp (f.T n)
    let hR n := mul_pos (hr₀ n) (Real.exp_pos (f.T n))
    let C n := C₀ (f.θ n)
    let qFull n := q (f.θ n)
    let head n := (focus (f.θ n)).val
    let hHead n := (focus (f.θ n)).isLt.le
    let hCut (j n : ℕ) := Nat.sub_le (head n) j
    let U₀ n := clampedScreeningInitial hClamp.le strength (ε' n) (C n)
      (φ.sample WN (ε' n)) (φ.measurable_sample WN (ε' n))
    let M n := physicalScreeningProductLaw P (L n) (qFull n)
    let U j n := physicalScreeningOnSchedulePrefix m hm (U₀ n) (qFull n) ((hCut j n).trans (hHead n))
    let cost := ldBudget strength ν tLim
    let v := varianceFlow strength tLim
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε' n*φ.radius)
      rate rareRate 1 (floor n) z₁ (f.T n) (U₀ n) (f.qHead n)) →
    (∀ n, (qFull n (focus (f.θ n))).radius = R n) →
    (∀ᶠ n in atTop, r₀ n ≤ terminalPhysicalRadius (ε' n) ∧ terminalPhysicalRadius (ε' n) ≤ 2 ∧
      B*terminalPhysicalRadius (ε' n) ≤ 8) →
    Tendsto (fun n => r₀ n/R n) atTop (𝓝 (0:ℝ)) →
    Tendsto floor atTop (𝓝 (0:ℝ)) →
    (∀ᶠ n in atTop, 0 ≤ floor n ∧ floor n ≤ roughThreshold strength (L n) k₀ ∧
      roughThreshold strength (L n) k₀ ≤ z₁) →
    (∀ᶠ n in atTop, |C n| * (r₀ n)^2 ≤ 1/8 ∧ |C n| * (r₀ n)^2 ≤ Sclip*(coupling strength (ε' n))^2) →
    (∀ b > cost, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-b*L n)) ≤ M n
      {w | screeningEnergy m hm (qFull n (focus (f.θ n))) (U 0 n) w 0 < 5*(qFull n (focus (f.θ n))).delta}) →
    let ρ n := (L n)^(-(20:ℝ))*R n
    let hρ n := mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε' n) (hε₁ (f.θ n))) _) (hR n)
    let qStart n := f.qHead n ∘ Fin.castLE (f.headStart_lt n).le
    let Y n := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘
      (physicalScreeningOnProduct m hm (U₀ n) (qStart n)).operator
    let Z n w := kernelPair (Y n w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let νStart n := physicalScreeningProductLaw P (L n) (qStart n)
    (f.mode = true → Tendsto (fun n => (L n : ℂ)*physicalTestedCovariance (νStart n) (Z n) (Z n))
      atTop (𝓝 (v : ℂ))) →
    let q₀ (j n : ℕ) := f.qHead n ∘ Fin.castLE (hCut j n)
    let ν₀ (j n : ℕ) := physicalScreeningProductLaw P (L n) (q₀ j n)
    let b₀ (j n : ℕ) := Real.exp (f.stop j n)*r₀ n
    let hb₀ (j n : ℕ) := mul_pos (Real.exp_pos (f.stop j n)) (hr₀ n)
    let V₁ (j n : ℕ) := effectivePotential (cutoffGreen m ((b₀ j n)^2) hm (pow_pos (hb₀ j n) 2)) ∘
      (physicalScreeningValidOnProduct hm (U₀ n) (q₀ j n)).operator
    let F₁ (j n : ℕ) := physicalRelativeCumulant (ν₀ j n) (mul_pos hα (sq_pos_of_pos (hb₀ j n)))
      (fun _ : Fin 1 => V₁ j n) physicalMeanEndpointOrder
    (∀ j, d.η j < barη → ∃ A₀ D₀ : ℕ → ℝ, Tendsto A₀ atTop (𝓝 0) ∧ Tendsto D₀ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, |physicalNormalizedMean P (L n) m hm (r₀ n) hClamp.le strength (ε' n)
        (φ.sample WN (ε' n)) (φ.measurable_sample WN (ε' n)) (q₀ j n)
        (unitTorusConstantDomain : UnitTorusL2) (C n,f.stop j n)| ≤ A₀ n ∧
        ordinaryCumulantNorm 1 (b₀ j n) (removeCumulantDiagonal (α*(b₀ j n)^2) (F₁ j n)) ≤ D₀ n) →
    let pref (j n : ℕ) := qFull n ∘ Fin.castLE ((hCut j n).trans (hHead n))
    let νFull (j n : ℕ) := physicalScreeningProductLaw P (L n) (pref j n)
    let V (j n : ℕ) := physicalScreeningValidOnProduct hm (U₀ n) (pref j n)
    let τ (j n : ℕ) := α*d.τ j n
    let hτ (j n : ℕ) := mul_pos hα (d.hτ₀ j n)
    let J j n p := effectiveMarked (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) ((V j n).operator p)
    let e := torusOperatorMode 1 (0:Grid 4)
    let mass (j n : ℕ) := ∫ p,kernelPair (J j n p) e e ∂(νFull j n)
    Tendsto (fun p : ℕ × ℕ => (mass p.1 p.2).re) rareIteratedLimit (𝓝 (responseFlow strength tLim)) →
    Tendsto (fun p : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (d.τ p.1 p.2))
      (removeCumulantDiagonal (τ p.1 p.2) (physicalRelativeCumulant (νFull p.1 p.2) (hτ p.1 p.2)
        (fun _ : Fin 1 => J p.1 p.2) physicalMeanEndpointOrder))) rareIteratedLimit (𝓝 0) →
    False := by
  intro q f floor d ε' hε' L r₀ hr₀ R hR C qFull head hHead hCut U₀ M U cost v
    hWindow hObserved hGeo hMicro hFloorLim hFloor hClip hEraw ρ hρ qStart Y Z νStart hCov
    q₀ ν₀ b₀ hb₀ V₁ F₁ hBands pref νFull V τ hτ J e mass hScalar hProj
  have hCutoff' : Tendsto ε' atTop cutoffFilter := hCutoff.comp f.strictMono.tendsto_atTop
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff'
  have hα₁ : α < 1 := by linarith only [hα']
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have haI : 0 < a⁻¹ := inv_pos.mpr ha₀
  have hb : 0 < f.b := haI.trans_le f.b_mem.1
  have hv : strength^2 ≤ v := by
    have hDen : 0 < flowDenominator strength tLim := flowDenominator_pos hStrength hCrit htLim.2
    have hDen₁ : flowDenominator strength tLim ≤ 1 := by
      unfold flowDenominator
      exact sub_le_self _ (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) htLim.1)
    exact (le_div_iff₀ hDen).mpr (mul_le_of_le_one_right (sq_nonneg strength) hDen₁)
  have hCost : 0 ≤ cost := by
    unfold cost ldBudget
    exact mul_nonneg (sub_nonneg.mpr hν')
      (div_nonneg (by unfold sobolevSq; positivity) (mul_nonneg (by norm_num) ((sq_nonneg strength).trans hv)))
  have hHead₀ (n : ℕ) : 0 < head n := (Nat.zero_le (f.stepHead 0 n).val).trans_lt (f.stepHead 0 n).isLt
  obtain ⟨hStop,hStopSmall⟩ := d.ordinary_highZoom_clock_inputs ha hBar head f.T hHead₀
    (fun n => (hWindow n).clock_lower) f.radius_initial
  have hMode : if f.mode then ∀ n, 0 ≤ f.T n-20*Real.log (L n) ∧ r₀ n*Real.exp (f.start n) = ρ n
      else ∀ n, f.start n=0 ∧ f.headStart n=0 := by
    split
    next h =>
      have hh := f.start_mode
      rw [if_pos h] at hh
      exact fun n => ⟨(hh n).1,(hh n).2.2⟩
    next h =>
      simpa only [if_neg h] using f.start_mode
  have hStartMode : (∀ᶠ n in atTop, r₀ n*Real.exp (f.start n) = ρ n) ∨
      (∀ᶠ n in atTop, f.headStart n=0 ∧ f.start n=0) := by
    by_cases h : f.mode=true
    · rw [if_pos h] at hMode
      exact Or.inl (.of_forall fun n => (hMode n).2)
    · rw [if_neg h] at hMode
      exact Or.inr (.of_forall fun n => (hMode n).symm)
  have hInv (n : ℕ) : d.L n = (R n)⁻¹ := by
    calc
      d.L n = ((d.L n)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (R n)⁻¹ := congrArg Inv.inv (f.radius_eq n)
  obtain ⟨Cwin,hCwin,hWinData⟩ := exists_physicalMarked_highZoom_full_rough_windows φ WN (B := B)
    (rareRate := rareRate) hm hδ hα hc
    hRate le_rfl hz₁ hH ha hClamp.le hCost
  obtain ⟨hGrid,hGapRaw,hRare,hWin⟩ := hWinData f C floor hε hCutoff hFloorLim
    (hFloor.mono fun _ h => ⟨h.1,h.2.1.trans h.2.2⟩) hWindow
  obtain ⟨hGap,_,_⟩ := physicalMarked_full_reached_readout hm hα qFull head hHead f.stepHead L r₀ f.T floor
    (fun n => ε' n*φ.radius) hr₀ U₀ d f.stop hWindow f.radius_at_cut f.stop_mem
  have hOrd := exists_physicalMarked_indexed_full_ordinary_profiles (barη := barη) hm hδ hδsmall hα hα'
    hc hRate hz₁ hStrength hSclip hCost hH hB hRareRate ha ha' hClamp hSize hk₀ hv φ WN d D
    qFull head f.headStart hHead f.headStart_lt ε' f.T C floor hε' (fun n => hε₁ (f.θ n)) hCutoff'
    f.stop f.mode hInv f.cutoff_at_cut hStop (fun j hj => .of_forall (hStopSmall j hj))
    (fun n => (f.start_mem n).2.2.2) hWindow (hFloor.mono fun _ h => h.2.1) hMicro
    (hClip.mono fun n h => by simpa only [mul_comm] using h.2) hMode hCov
  obtain ⟨Cerr,Eerr,X,hCerr,hEerr,hBad,hInt,hMgf⟩ := hOrd hBands
  have hGramData := d.exists_physicalMarked_reached_Gram_exclusions (k₀ := k₀)
    (μ := responseFlow strength tLim) hm hδ hδsmall hα hα' hc
    hRate le_rfl hz₁ hH (show 0 < cost+1 from add_pos_of_nonneg_of_pos hCost zero_lt_one)
    (lt_add_of_pos_right cost zero_lt_one) hB hRareRate ha hStrength hb hClamp.le hSclip φ WN
    qFull head f.headStart hHead (fun n => (f.headStart_lt n).le) ε' f.T C floor hε'
    (fun n => hε₁ (f.θ n)) f.ratio_bounds
  obtain ⟨MarkedBad,hMarked,hGram⟩ := hGramData hCutoff' hMicro hWindow
    (hFloor.mono fun _ h => ⟨h.1.trans h.2.1,h.2⟩) (fun n => (f.start_mem n).2.2.2) hStartMode
    (hClip.mono fun _ h => ⟨hSize,h⟩) (fun n => (f.radius_eq n).symm) (by
      intro j n
      calc
        d.τ j n = (Real.sqrt (d.τ j n))^2 := (Real.sq_sqrt (d.hτ₀ j n).le).symm
        _ ≤ ((d.L n)⁻¹)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (f.radius_le j n) 2
        _ = (R n)^2 := congrArg (·^2) (f.radius_eq n))
    (fun j hj n => by simpa only [PhysicalMarkedHighZoomClock.stop, if_neg (by omega : j≠0)] using f.cutoff_at_cut j n)
    hGap hScalar hProj
  refine physicalMarked_highZoom_contradiction_on_schedule φ WN hm hδ hα hα₁ hc ha hB hClamp.le
    hStrength hCrit hν hν' htLim.2 hRareRate hCwin.le hTalenti hBudget d L ε'
    (fun n => terminalPhysicalRadius (ε' n)) C hL hε' hGeo (fun n => focus (f.θ n)) f.stepFull
    (fun j n => ⌈(Real.sqrt (d.τ j n))⁻¹⌉₊) (fun j n => (hGrid j n).1) hb zero_le_one
    haI ((inv_lt_one₀ ha₀).2 ha) (one_le_pow₀ ha.le) (fun j => (f.ratio_bounds j).1)
    (fun j => by simpa only [one_mul] using (f.ratio_bounds j).2) (fun j => (f.ratio_adjacent j).1)
    (f.heat_cut hHeat) (fun j => (f.ratio_adjacent j).2) (fun j => f.b*(a⁻¹)^j)
    (fun j => mul_pos hb (pow_pos haI j)) (fun _ => le_rfl)
    (fun j => by simpa only [one_mul] using mul_le_of_le_one_left (pow_nonneg haI.le j) f.b_mem.2)
    D Eerr 4 hCerr hBar₀ hEerr X MarkedBad
    (fun n => (hObserved n).trans (f.radius_eq n).symm) f.step_adjacent f.step_limit
    (fun j => .of_forall (hRare j)) hEraw hBad ?_ hMarked hGapRaw (fun j n => (hGrid j n).2) hInt hMgf hGram
  exact fun j K => ⟨cost+1,lt_add_of_pos_right _ zero_lt_one,
    by simpa only [neg_mul] using hWin j K⟩

end FixedMass
