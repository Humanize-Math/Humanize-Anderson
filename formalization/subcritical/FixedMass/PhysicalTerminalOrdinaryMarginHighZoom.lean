import FixedMass.PhysicalOrdinaryHighZoomIndexedAnalysis
import FixedMass.PhysicalTerminalOrdinaryWindowSequence
import FixedMass.PhysicalTerminalOrdinaryProbeMeanBands
import FixedMass.PhysicalRareStartCovarianceFromHistory
import FixedMass.PhysicalRareStartModeSubsequence
import FixedMass.PhysicalRareScreenedStartFraction
import FixedMass.PhysicalOrdinaryHighZoomClock
import FixedMass.PhysicalOrdinaryHighZoomStop
import FixedMass.PhysicalFixedMassParameterChoice
import FixedMass.PhysicalOrdinaryFirstExitMargin

/-! The high positive-threshold alternative at the terminal shooter's
actual reached cutoff. Both possible start regimes are selected from
that same sequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalOrdinary_margin_no_highZoom_failure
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
    ∃ Bbudget > 0,
    ∀ {S Aband K before tailRate : ℝ}, 0 ≤ S → 0 ≤ Aband → 1 ≤ K → 0 < before → 0 < tailRate →
    before*z₁^2 < d →
    (∀ v ∈ Icc (0:ℝ) (Bmass*strength^2),
      Real.sqrt (2*(((8/7:ℝ)^2)*before)*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) ∧
      Bbudget*Real.sqrt (2*(((8/7:ℝ)^2)*before)*v) < 1) →
    ∀ (ε C u z : ℕ → ℝ) (i : ℕ → ℕ)
      (hε : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k < 1)
      (hCutoff : Tendsto ε atTop cutoffFilter)
      (tailConstant zMin zMax weakLower weakRate : ℕ → ℝ) (rareRate : ℕ → ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℕ → ℝ → Prop),
    let L (k : ℕ) := logCutoff (ε k)
    let r₀ (k : ℕ) := c*ε k
    let hr₀ (k : ℕ) := mul_pos hc (hε k)
    let n (k : ℕ) := screeningCount (r₀ k) a (terminalPhysicalRadius (ε k))
    let q (k : ℕ) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε k)) (hr₀ k) ha B δ
    let s (k : ℕ) := physicalTerminalShootingClock a (terminalPhysicalClock c (ε k))
    let data (k : ℕ) := physicalContinuationData P (L k) m hm (hr₀ k) hα hA.le strength (ε k)
      (φ.sample W (ε k)) (φ.measurable_sample W (ε k)) (q k) (s k) (unitTorusConstantDomain : UnitTorusL2)
        Aband (tailConstant k) (zMin k) (zMax k) (weakLower k) (weakRate k) (rareRate k)
        (momentBefore k) (momentJump k) (C k)
    ∀ hi : ∀ k, i k ≤ n k, (∀ k, u k ∈ Icc (0:ℝ) 1) →
    let T (k : ℕ) := s k (i k)+(s k (i k+1)-s k (i k))*u k
    let r (k : ℕ) := r₀ k*Real.exp (T k)
    (∀ᶠ k in atTop, let ζ := roughThreshold strength (L k) k₀;
      |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ ∧ ζ ≤ z k ∧
      tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧ (∀ j < n k, d ≤ rareRate k j)) →
    (∀ᶠ k in atTop, (data k).StrictRough ((data k).tailBefore 0 0) ∧
      (∀ j ≤ n k, (data k).History j → (data k).Rough ((data k).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data k).weakBefore j w) ∧
      (data k).History (i k) ∧ (data k).MeanPrefix (i k) (u k)) →
    (∀ᶠ k in atTop, z k ≤ z₁) →
    (∀ᶠ k in atTop, Real.exp (-(before*L k*(z k)^2)) ≤ (data k).tailBefore (i k) (u k) (7*z k/8)) →
    ∀ {w tLim : ℝ}, w ∈ Ioc 0 z₁ → tLim ∈ Icc 0 1 →
      Tendsto (fun k ↦ ε k/r k) atTop (𝓝 (0:ℝ)) → Tendsto z atTop (𝓝 w) →
      Tendsto (fun k ↦ scaleFraction (ε k) c (r k)) atTop (𝓝 tLim) → False := by
  obtain ⟨Bwin,hBwin,hWindow⟩ := exists_eventually_physicalTerminalOrdinaryWindow_of_continuation hm hδ hδsmall
  obtain ⟨Bmean,hBmean,hMean⟩ := exists_physicalTerminalOrdinary_probe_mean_bands_of_continuation hm hδ hδsmall
  obtain ⟨Bcov,hBcov,hCov⟩ := exists_geometric_screenedStart_covariance_of_history hm hδ hδsmall
  refine ⟨max Bwin (max Bmean Bcov),hBwin.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α A dRare strength Bmass z₁ M κ k₀
    hc ha ha' hα hα' hA hStep hSize hdRare hStrength hCrit hBmass hz₁ hz₁₁ hk₀ hM hκ hκ₁ hTalenti e₃ e₄
  have hBwindow : Bwin ≤ B := (le_max_left _ _).trans hBwidth
  have hBmean' : Bmean ≤ B := ((le_max_left _ _).trans (le_max_right Bwin _)).trans hBwidth
  have hBcov' : Bcov ≤ B := ((le_max_right _ _).trans (le_max_right Bwin _)).trans hBwidth
  have hB := hBwin.trans hBwindow
  have hB' := (by norm_num : (0:ℝ) ≤ 16).trans hB
  obtain ⟨Bbudget,hBbudget,hClose⟩ := exists_physicalOrdinary_highZoom_no_failure_of_indexed_modes hm hδ hδsmall hα hα' hM
  refine ⟨Bbudget,hBbudget,?_⟩
  intro S Aband K before tailRate hS hAband hK hBefore hTailRate hRateRare hRateBudget
    ε C u z i hε hε₁ hCutoff tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump
    L r₀ hr₀ n q s data hi hu T r hPar hHistory hUpper hFailure w tLim hw htLim hZoom hz hFraction
  let ζ (k : ℕ) := roughThreshold strength (L k) k₀
  let floor (k : ℕ) := K*ζ k
  let H := (5/2)*B*(a/(a-1))+φ.radius/c
  let U₀ (k : ℕ) := clampedScreeningInitial hA.le strength (ε k) (C k) (φ.sample W (ε k)) (φ.measurable_sample W (ε k))
  let q' (k : ℕ) := q k ∘ Fin.castLE (hi k)
  have hPar' : ∀ᶠ k in atTop, |C k| * (r₀ k)^2 ≤ S*(coupling strength (ε k))^2 ∧
      zMin k ≤ ζ k ∧ z₁ ≤ zMax k ∧ weakLower k ≤ K*ζ k ∧ tailRate ≤ tailConstant k ∧ tailRate ≤ weakRate k ∧
      ∀ j < n k, dRare ≤ rareRate k j :=
    hPar.mono fun _ hk ↦ ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.2⟩
  obtain ⟨hH,hWindow⟩ := hWindow hBwindow φ W (d := dRare) (S := S) (Aband := Aband)
    (k₀ := k₀) (tailRate := tailRate) hc ha hα hA.le hStep hSize hStrength hz₁ hK
  have hWin := hWindow ε C u i hε hCutoff tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump hi hu hPar' hHistory
  obtain ⟨θ₀,d₀,b,step₀,hθ₀,hb,hR₀,hτ₀,hRadius₀,hTime₀,hLe₀,hCut₀,hGeom,hMono,hStepRatio,hAdj₀,hStepLim₀,hWin₀⟩ :=
    exists_physicalOrdinary_highZoom_scales_of_eventually_reached_windows hm hα ha hc ε
      (fun k ↦ ε k*φ.radius) L floor T hε hCutoff U₀ q'
      (hWin.mono fun _ hk ↦ ⟨hk.1,hk.2.1⟩) hZoom
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  obtain ⟨θ₁,mode,hθ₁,hStart₀,hMode₀⟩ := exists_physicalRare_start_mode_subsequence ha (L ∘ θ₀) (r₀ ∘ θ₀)
    (T ∘ θ₀) (i ∘ θ₀) (hL.comp hθ₀.tendsto_atTop) (fun k ↦ hr₀ (θ₀ k))
    (fun k ↦ (Nat.zero_le (step₀ 0 k).val).trans_lt (step₀ 0 k).isLt)
    (fun k ↦ (hWin₀ k).clock_lower) (fun k ↦ (hWin₀ k).clock_upper)
  let θ := θ₀ ∘ θ₁
  have hθ : StrictMono θ := hθ₀.comp hθ₁
  have hθ' := hθ.tendsto_atTop
  let d := d₀.subsequence θ₁ hθ₁
  let ε' := ε ∘ θ
  let r' := r ∘ θ
  let T' := T ∘ θ
  let L' := L ∘ θ
  let z' (k : ℕ) := 7*z (θ k)/8
  let w' := 7*w/8
  let rate' := ((8/7:ℝ)^2)*before
  let q'' (k : ℕ) := q' (θ k)
  let cut (j k : ℕ) := i (θ k)-j
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let stop (j k : ℕ) := if j=0 then T' k else t (cut j k)
  let start (k : ℕ) := max 0 (T' k-20*Real.log (L' k))
  let head (k : ℕ) := screeningClockPrefixIndex t (i (θ k)) (start k)
  have hStart (k : ℕ) := hStart₀ k
  have hHead (k : ℕ) : head k < i (θ k) := (hStart k).2.2.1
  let ρ (k : ℕ) := (L' k)^(-(20:ℝ))*r' k
  have hρ (k : ℕ) : 0 < ρ k :=
    mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε (θ k)) (hε₁ (θ k))) _) (mul_pos (hr₀ (θ k)) (Real.exp_pos _))
  have hMode : if mode then ∀ k, 0 ≤ T' k-20*Real.log (L' k) ∧ r₀ (θ k)*Real.exp (start k) = ρ k
      else ∀ k, start k=0 ∧ head k=0 := by
    cases mode
    · exact hMode₀
    · exact fun k ↦ ⟨(hMode₀ k).1,(hMode₀ k).2.2⟩
  have hRad (k : ℕ) : d.L k = (r' k)⁻¹ := by
    have hh := congrArg Inv.inv (hR₀ (θ₁ k))
    simpa only [inv_inv] using hh
  have hτ (k : ℕ) : d.τ 0 k = (r' k)^2 := by
    exact (hτ₀ (θ₁ k)).trans (congrArg (·^2) (hR₀ (θ₁ k)))
  have hClockInputs := d.ordinary_highZoom_clock_inputs ha (barη := (1/2:ℝ)) (by norm_num)
    (i ∘ θ) T' (fun k ↦ (Nat.zero_le (step₀ 0 (θ₁ k)).val).trans_lt (step₀ 0 (θ₁ k)).isLt)
    (fun k ↦ (hWin₀ (θ₁ k)).clock_lower) (fun k ↦ (hτ k).trans (by rw [hRad,inv_inv]))
  have hFloor : ∀ᶠ k in atTop, 0 ≤ floor (θ k) ∧ floor (θ k) ≤ roughThreshold strength (L' k) (k₀+1) := by
    filter_upwards [hθ'.eventually hWin,
      (hCutoff.comp hθ').eventually (eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ K k₀)]
      with k hk hc
    exact ⟨hk.2.2.1,hc.2.1⟩
  have hZLim : Tendsto z' atTop (𝓝 w') := ((hz.comp hθ').const_mul 7).div_const 8
  have hw' : 0 < w' := by
    have hw₀ : 0 < w := hw.1
    dsimp only [w']
    positivity
  have hw'₁ : w' ≤ 1 := by dsimp only [w']; linarith only [hw.2.trans hz₁₁]
  have hZ₁ : ∀ᶠ k in atTop, z' k ≤ 1 := by
    filter_upwards [hθ'.eventually hUpper] with k hk
    dsimp only [z']
    linarith only [hk.trans hz₁₁]
  have hRate' : rate'*(w')^2 < dRare := by
    have hh : rate'*(w')^2 = before*w^2 := by
      simpa only [rate',w',mul_one] using physicalOrdinary_margin_exponent before 1 w
    rw [hh]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2 2) hBefore.le) hRateRare
  have hStopRate : α*a^4 ≤ 1 := by
    have hδa : a^2 ≤ 9/8 := hStep.trans (by linarith only [hδsmall])
    have hh : a^4 ≤ (9/8:ℝ)^2 := by
      calc
        a^4 = (a^2)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg a) hδa 2
    exact ((mul_le_mul_of_nonneg_right hα' (by positivity : 0 ≤ a^4)).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))).trans (by norm_num)
  let v₀ := if mode then varianceFlow strength tLim else strength^2
  have hv₀ : strength^2 ≤ v₀ ∧ v₀ ≤ Bmass*strength^2 := by
    have hMass := (mul_le_mul_of_nonneg_right hBmass.le (sq_nonneg strength))
    rw [← div_eq_inv_mul] at hMass
    cases mode
    · exact ⟨le_rfl, (le_of_eq (varianceFlow_initial strength).symm).trans
        ((varianceFlow_bounds_on_unit_interval hStrength hCrit ⟨le_rfl,zero_le_one⟩).2.trans hMass)⟩
    · have h := varianceFlow_bounds_on_unit_interval hStrength hCrit htLim
      exact ⟨h.1,h.2.trans hMass⟩
  obtain ⟨hSob,hBudget⟩ := hRateBudget v₀ ⟨(sq_nonneg _).trans hv₀.1,hv₀.2⟩
  have hFail : ∀ᶠ k in atTop, Real.exp (-(rate'*L' k*(z' k)^2)) ≤
      physicalOrdinaryRoughTail P (L' k) m hm (hr₀ (θ k)) hα (U₀ (θ k)) (q'' k ∘ Fin.castLE (Nat.sub_le _ 0))
        (T' k) (z' k) := by
    filter_upwards [hθ'.eventually hFailure] with k hk
    change _ ≤ (if hj : i (θ k) ≤ n (θ k) then physicalOrdinaryRoughTail P (L (θ k)) m hm
      (hr₀ (θ k)) hα (U₀ (θ k)) (q (θ k) ∘ Fin.castLE hj) (T (θ k)) (z' k) else 0) at hk
    rw [dif_pos (hi (θ k))] at hk
    have hQ : q'' k ∘ Fin.castLE (Nat.sub_le (i (θ k)) 0) = q' (θ k) := by
      funext j
      exact congrArg (q'' k) (Fin.ext rfl)
    rw [hQ]
    simpa only [rate',z',physicalOrdinary_margin_exponent,L',T',q'] using hk
  obtain ⟨A₀,D₀,hA₀,hD₀,hMeanBounds⟩ := hMean hBmean' φ W hc ha hα hα' hA hStep hSize hStrength hCrit
    hBmass hdRare hTailRate hk₀ hS hAband hz₁ hK e₃ e₄ ε C u i hε hCutoff tailConstant zMin zMax weakLower
    weakRate rareRate momentBefore momentJump hi hu hPar' hHistory
  have hPreparedCov := hCov hBcov' φ W (K := K) (Aclip := S) (Aband := Aband) hc ha hα hα' hA hStep hSize
    hdRare hTailRate hStrength hCrit hBmass hS hAband htLim.2 hk₀ e₃ e₄ (I := ℕ) (l := atTop)
  let uHead (k : ℕ) := (start k-t (head k))/Real.log a
  let qHead (k : ℕ) := (q'' k) ∘ Fin.castLE (hHead k).le
  let ν (k : ℕ) := physicalScreeningProductLaw P (L' k) (qHead k)
  let Vstart (k : ℕ) := effectivePotential (cutoffGreen m ((ρ k)^2) hm (pow_pos (hρ k) 2)) ∘
    (physicalScreeningOnProduct m hm (U₀ (θ k)) (qHead k)).operator
  let Ystart (k : ℕ) w := kernelPair (Vstart k w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
  have hCovActual (hTrue : mode=true) :
      Tendsto (fun k ↦ (L' k:ℂ)*physicalTestedCovariance (ν k) (Ystart k) (Ystart k))
        atTop (𝓝 (v₀ : ℂ)) := by
    have hModeTrue : ∀ k, 0 ≤ T' k-20*Real.log (L' k) ∧ r₀ (θ k)*Real.exp (start k)=ρ k := by
      simpa only [hTrue,if_pos rfl] using hMode
    have hStartEq (k : ℕ) : start k = T' k-20*Real.log (L' k) := max_eq_right (hModeTrue k).1
    have hFrac := physicalRare_screenedStart_fraction_of_observed_scale hc ε' T' start
      (fun k ↦ hε (θ k)) (hCutoff.comp hθ') (hθ'.eventually (hWin.mono fun _ hk ↦ hk.2.1))
      (.of_forall hStartEq) (hFraction.comp hθ')
    have hHead' (k : ℕ) : head k ≤ n (θ k) := (hHead k).le.trans (hi (θ k))
    have hU (k : ℕ) : uHead k ∈ Icc (0:ℝ) 1 := by
      have hh := (hStart k).2.2.2
      have hℓ : t (head k+1)-t (head k) = Real.log a := by
        dsimp only [t]
        push_cast
        ring
      exact ⟨div_nonneg (sub_nonneg.mpr hh.1) (Real.log_pos ha).le,
        (div_le_one (Real.log_pos ha)).2 ((sub_le_sub_right hh.2.le _).trans_eq hℓ)⟩
    have hUeq : ∀ᶠ k in atTop, start k = s (θ k) (head k)+
        (s (θ k) (head k+1)-s (θ k) (head k))*uHead k := by
      filter_upwards [(hCutoff.comp hθ').eventually
        (eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB' hStep)] with k hGeometry
      obtain ⟨_,_,_,_,_,_,_,_,_,hN,_⟩ := hGeometry (hε (θ k))
      have hn' : (n (θ k):ℝ)*Real.log a ≤ terminalPhysicalClock c (ε (θ k)) := hN
      have hL := physicalTerminalShootingClock_eq_at_prefix ha.le hn' (hHead' k)
      have hR := physicalTerminalShootingClock_eq_at_prefix ha.le hn' ((hHead k).trans_le (hi (θ k)))
      change s (θ k) (head k) = t (head k) at hL
      change s (θ k) (head k+1) = t (head k+1) at hR
      rw [hL,hR]
      dsimp only [t,uHead]
      push_cast
      field_simp [(Real.log_pos ha).ne']
      <;> ring
    have hDataHead : ∀ᶠ k in atTop, |C (θ k)| * (r₀ (θ k))^2 ≤ S*(coupling strength (ε' k))^2 ∧
      zMin (θ k) ≤ ζ (θ k) ∧ roughThreshold strength (L' k) (k₀+1) ≤ zMax (θ k) ∧
      weakLower (θ k) ≤ K*ζ (θ k) ∧ tailRate ≤ tailConstant (θ k) ∧ tailRate ≤ weakRate (θ k) ∧
      (∀ j < n (θ k), dRare ≤ rareRate (θ k) j) ∧
      (data (θ k)).StrictRough ((data (θ k)).tailBefore 0 0) ∧
      (∀ j ≤ head k, (data (θ k)).History j → (data (θ k)).Rough ((data (θ k)).tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, (data (θ k)).weakBefore j w) ∧
      (data (θ k)).History (head k) ∧ (data (θ k)).MeanPrefix (head k) (uHead k) := by
      filter_upwards [hθ'.eventually hPar',hθ'.eventually hHistory,
        (hCutoff.comp hθ').eventually (eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ K k₀)]
        with k hp hh hZ
      have hHist : (data (θ k)).History (head k) := fun j hj ↦ hh.2.2.1 j (hj.trans_le (hHead k).le)
      have hMean' := ContinuationData.meanPrefix_mono
        (ContinuationData.meanPrefix_earlier hh.2.2.2 (hHead k)) (hU k).2
      exact ⟨hp.1,hp.2.1,hZ.2.2.trans hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2,hh.1,fun j hj ↦ hh.2.1 j (hj.trans (hHead' k)),hHist,hMean'⟩
    have hCov' := hPreparedCov ε' (C ∘ θ) ρ start uHead (fun k ↦ hε (θ k)) (hCutoff.comp hθ') hρ
      hFrac.1 head (tailConstant ∘ θ) (zMin ∘ θ) (zMax ∘ θ) (weakLower ∘ θ) (weakRate ∘ θ) (rareRate ∘ θ)
      (momentBefore ∘ θ) (momentJump ∘ θ) hHead'
      (by filter_upwards [hFrac.2,hUeq] with k hk heq
          exact ⟨(hModeTrue k).2,hk,(hStart k).2.2.2.1,heq,hU k⟩) hDataHead
    have hQ (k : ℕ) : q (θ k) ∘ Fin.castLE (hHead' k) = qHead k := by
      funext j
      exact congrArg (q (θ k)) (Fin.ext rfl)
    have hv₀t : v₀ = varianceFlow strength tLim := by simp only [v₀,hTrue,if_true]
    rw [hv₀t]
    refine hCov'.congr fun k ↦ ?_
    let M (p : Fin (head k) → ScreeningRadius) := physicalScreeningProductLaw P (L' k) p
    let Y (p : Fin (head k) → ScreeningRadius) w := kernelPair
      (effectivePotential (cutoffGreen m ((ρ k)^2) hm (pow_pos (hρ k) 2))
        ((physicalScreeningOnProduct m hm (U₀ (θ k)) p).operator w))
      (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let F (p : Fin (head k) → ScreeningRadius) := (L' k:ℂ)*physicalTestedCovariance (M p) (Y p) (Y p)
    change F (q (θ k) ∘ Fin.castLE (hHead' k)) = F (qHead k)
    exact congrArg F (hQ k)
  obtain ⟨D⟩ := exists_rareWeightedProbeFamily
  have hMicro : Tendsto (fun n ↦ r₀ (θ n)/r' n) atTop (𝓝 0) := by
    have h := ((hZoom.comp hθ').const_mul c).congr (fun n ↦ show c*(ε (θ n)/r' n) = r₀ (θ n)/r' n by
      dsimp only [r₀]
      ring)
    simpa only [mul_zero] using h
  have hCounter : ∀ᶠ k in atTop, (r₀ (θ k))^2*|C (θ k)| ≤ S*(coupling strength (ε' k))^2 :=
    (hθ'.eventually hPar').mono fun _ hk ↦ (le_of_eq (mul_comm _ _)).trans hk.1
  refine hClose P φ W hTalenti hc ha ha' hB hA hSize hStrength hH hTailRate hdRare hS (Nat.succ_le_succ (Nat.zero_le k₀))
    (mul_nonneg (sq_nonneg _) hBefore.le) hw' hw'₁ hz₁ hv₀.1 hRate' hκ hκ₁ hSob hBudget
    d D ε' T' (C ∘ θ) (floor ∘ θ) z' (fun k ↦ hε (θ k)) (fun k ↦ hε₁ (θ k)) (hCutoff.comp hθ') hZLim
    (by simpa only [floor,Function.comp_apply,mul_zero] using
      ((tendsto_roughThreshold_atTop_zero strength k₀).comp (hL.comp hθ')).const_mul K)
    q'' head hHead cut (fun j k ↦ Nat.sub_le _ _) (fun j k ↦ step₀ j (θ₁ k)) stop
    (fun j ↦ b*(a⁻¹)^j) (fun j ↦ mul_pos ((inv_pos.mpr (zero_lt_one.trans ha)).trans_le hb.1)
      (pow_pos (inv_pos.mpr (zero_lt_one.trans ha)) _))
    mode (barη := 1/2) (by norm_num) ((inv_pos.mpr (zero_lt_one.trans ha)).trans_le hb.1)
    zero_le_one (inv_pos.mpr (zero_lt_one.trans ha)) ((inv_lt_one₀ (zero_lt_one.trans ha)).2 ha)
    (one_le_pow₀ ha.le) (fun j ↦ (hGeom j).1) (fun j ↦ (hGeom j).2.trans_eq (one_mul _).symm)
    (fun j ↦ (hMono j).1) (hStepRatio hStopRate) (fun j ↦ (hMono j).2)
    hRad hτ (fun j k ↦ hTime₀ j (θ₁ k)) (fun j k ↦ hCut₀ j (θ₁ k)) hClockInputs.1
    (fun j hj ↦ .of_forall (hClockInputs.2 j hj)) (fun j k ↦ Nat.sub_le _ _)
    (fun j ↦ hθ₁.tendsto_atTop.eventually (hAdj₀ j)) (fun j ↦ ((hStepLim₀ j).comp hθ₁.tendsto_atTop).congr
      (fun k ↦ congrArg ((q'' k (step₀ j (θ₁ k))).radius/·) (hR₀ (θ₁ k))))
    (fun k ↦ hWin₀ (θ₁ k)) hFloor hZ₁ (fun k ↦ (hStart k).2.2.2) hMicro
    hCounter
    hMode hCovActual ?_ hFail
  intro j hj
  refine ⟨A₀ ∘ θ,D₀ ∘ θ,hA₀.comp hθ',hD₀.comp hθ',?_⟩
  exact (hθ'.eventually hMeanBounds).mono fun k hm ↦
    hm (cut j k) (Nat.sub_le _ _) (stop j k) (hCut₀ j (θ₁ k))

end FixedMass

