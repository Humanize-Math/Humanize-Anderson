import FixedMass.PhysicalOrdinaryHighZoomReached
import FixedMass.PhysicalRareIndexedReachedBadEvents
import FixedMass.PhysicalRareIndexedModeProfiles
import FixedMass.PhysicalRareScreenedStartInputs
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The positive high-zoom contradiction uses the genuine raw or
screened profile and its actual weighted bad events under the reached
screening product law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 8200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_highZoom_no_failure_of_indexed_modes
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα' : α ≤ 1/4) (hM : 0 ≤ M) :
    ∃ Bbudget > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hTalenti : TalentiSharpSobolev4)
    {c a B Bclamp strength H tailRate dRare K : ℝ} {k₀ : ℕ}
    (hc : 0 < c) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hB : 16 ≤ B) (hClamp : 0 < Bclamp) (hSize : Bclamp*c^2 ≤ 1/8)
    (hStrength : 0 < strength) (hH : 0 ≤ H) (hTailRate : 0 < tailRate) (hdRare : 0 < dRare)
    (hK : 0 ≤ K) (hk₀ : 1 ≤ k₀)
    {rate zLim z₁ v κ : ℝ}
    (hRate : 0 ≤ rate) (hzLim : 0 < zLim) (hzLim₁ : zLim ≤ 1) (hz₁ : 0 < z₁)
    (hVariance : strength^2 ≤ v) (hdCost : rate*zLim^2 < dRare) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSob : Real.sqrt (2*rate*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq))
    (hBudget : Bbudget*Real.sqrt (2*rate*v) < 1)
    (d : RareRayleighScales) (D : RareWeightedProbeFamily)
    (ε T C₀ floor z : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hCutoff : Tendsto ε atTop cutoffFilter) (hz : Tendsto z atTop (𝓝 zLim))
    (hzFloor : Tendsto floor atTop (𝓝 0)) {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head : ℕ → ℕ) (hHead : ∀ n, head n < N n)
    (cut : ℕ → ℕ → ℕ) (hCut : ∀ j n, cut j n ≤ N n) (step : ℕ → ∀ n, Fin (N n))
    (stop : ℕ → ℕ → ℝ) (aStep : ℕ → ℝ) (haStep : ∀ j, 0 < aStep j)
    (mode : Bool) {barη P₀ Q₀ p G : ℝ} (hbarη : 0 < barη)
    (hP₀ : 0 < P₀) (hQ₀ : 0 ≤ Q₀) (hp : 0 < p) (hp₁ : p < 1) (hG : 1 ≤ G)
    (hLower : ∀ j, P₀*p^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q₀*p^j)
    (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1)),
    let L (n : ℕ) := logCutoff (ε n)
    let r₀ (n : ℕ) := c*ε n
    let hr₀ (n : ℕ) := mul_pos hc (hε n)
    let R (n : ℕ) := r₀ n*Real.exp (T n)
    let hR (n : ℕ) := mul_pos (hr₀ n) (Real.exp_pos (T n))
    let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
    let ρ (n : ℕ) := (L n)^(-(20:ℝ))*R n
    let hρ (n : ℕ) := mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε n) (hε₁ n)) _) (hR n)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let U₀ (n : ℕ) := clampedScreeningInitial hClamp.le strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    let qHead (n : ℕ) := q n ∘ Fin.castLE (hHead n).le
    let ν (n : ℕ) := physicalScreeningProductLaw P (L n) (qHead n)
    let Us (n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (qHead n)
    let Vstart (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Us n).operator
    let Ystart (n : ℕ) w := kernelPair (Vstart n w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ n, d.L n = (R n)⁻¹) →
    (∀ n, d.τ 0 n = (R n)^2) →
    (∀ j n, d.τ j n = cutoffTime (r₀ n) (stop j n)) →
    (∀ j n, stop j n ∈ Icc (t (cut j n)) (if cut j n=N n then T n else t (cut j n+1))) →
    (∀ j n, 0 ≤ stop j n ∧ stop j n ≤ T n) →
    (∀ j, d.η j < barη → ∀ᶠ n in atTop, cut j n < N n ∧ t (cut j n) ≤ stop j n ∧
      stop j n ≤ t (cut j n+1) ∧ stop j n ≤ T n) →
    (∀ j n, cut j n ≤ cut 0 n) →
    (∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) →
    (∀ j, Tendsto (fun n ↦ (q n (step j n)).radius/R n) atTop (𝓝 (aStep j))) →
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
      tailRate dRare 1 (floor n) z₁ (T n) (U₀ n) (q n)) →
    (∀ᶠ n in atTop, 0 ≤ floor n ∧ floor n ≤ roughThreshold strength (L n) k₀) →
    (∀ᶠ n in atTop, z n ≤ 1) →
    (∀ n, t (head n) ≤ start n ∧ start n < t (head n+1)) →
    Tendsto (fun n ↦ r₀ n/R n) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (r₀ n)^2*|C₀ n| ≤ K*(coupling strength (ε n))^2) →
    (if mode then ∀ n, 0 ≤ T n-20*Real.log (L n) ∧ r₀ n*Real.exp (start n) = ρ n
      else ∀ n, start n = 0 ∧ head n = 0) →
    (mode = true → Tendsto (fun n ↦ (L n : ℂ)*physicalTestedCovariance (ν n) (Ystart n) (Ystart n))
      atTop (𝓝 (v : ℂ))) →
    let q₀ (j n : ℕ) := q n ∘ Fin.castLE (hCut j n)
    let ν₀ (j n : ℕ) := physicalScreeningProductLaw P (L n) (q₀ j n)
    let b₀ (j n : ℕ) := Real.exp (stop j n)*r₀ n
    let hb₀ (j n : ℕ) := mul_pos (Real.exp_pos (stop j n)) (hr₀ n)
    let V₁ (j n : ℕ) := effectivePotential (cutoffGreen m ((b₀ j n)^2) hm (pow_pos (hb₀ j n) 2)) ∘
      (physicalScreeningValidOnProduct hm (U₀ n) (q₀ j n)).operator
    let F₁ (j n : ℕ) := physicalRelativeCumulant (ν₀ j n) (mul_pos hα (sq_pos_of_pos (hb₀ j n)))
      (fun _ : Fin 1 ↦ V₁ j n) physicalMeanEndpointOrder
    (∀ j, d.η j < barη → ∃ A₀ D₀ : ℕ → ℝ, Tendsto A₀ atTop (𝓝 0) ∧ Tendsto D₀ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, |physicalNormalizedMean P (L n) m hm (r₀ n) hClamp.le strength (ε n)
        (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n)) (q₀ j n)
        (unitTorusConstantDomain : UnitTorusL2) (C₀ n,stop j n)| ≤ A₀ n ∧
        ordinaryCumulantNorm 1 (b₀ j n) (removeCumulantDiagonal (α*(b₀ j n)^2) (F₁ j n)) ≤ D₀ n) →
    (∀ᶠ n in atTop, Real.exp (-(rate*L n*(z n)^2)) ≤
      physicalOrdinaryRoughTail P (L n) m hm (hr₀ n) hα (U₀ n) (q₀ 0 n) (T n) (z n)) →
    False := by
  obtain ⟨Bbudget,hBbudget,hReached⟩ := exists_physicalOrdinary_highZoom_no_failure_on_reached_windows
    hm hδ hα (by linarith only [hα']) hM
  refine ⟨Bbudget,hBbudget,?_⟩
  intro Ω _ P _ φ WN hTalenti c a B Bclamp strength H tailRate dRare K k₀ hc ha ha' hB hClamp hSize
    hStrength hH hTailRate hdRare hK hk₀ rate zLim z₁ v κ hRate hzLim hzLim₁ hz₁ hVariance hdCost hκ hκ₁
    hSob hBudget d D ε T C₀ floor z hε hε₁ hCutoff hz hzFloor N q head hHead cut hCut step stop aStep haStep
    mode barη P₀ Q₀ p G hbarη hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier
    L r₀ hr₀ R hR start ρ hρ t U₀ μ qHead ν Us Vstart Ystart
    hRad hτ₀ hτ hCutTime hAllStop hStop hOrder hAdj hStepLim hWin hFloor hZ₁ hHeadClock hMicro hCounter hMode
    hCov q₀ ν₀ b₀ hb₀ V₁ F₁ hBands hFail
  let cost := rate*zLim^2
  have hCost₀ : 0 ≤ cost := mul_nonneg hRate (sq_nonneg _)
  let J := cost+1
  have hJ : 0 < J := add_pos_of_nonneg_of_pos hCost₀ zero_lt_one
  have hJ' : cost < J := lt_add_of_pos_right _ zero_lt_one
  have hV : 0 ≤ v := (sq_nonneg strength).trans hVariance
  have hEll : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hInv (n : ℕ) : (d.L n)⁻¹ = R n := by rw [hRad,inv_inv]
  have hPeriod : Tendsto (fun n ↦ 1/R n) atTop atTop :=
    d.hL.congr (fun n ↦ (hRad n).trans (one_div _).symm)
  have hRadius (j n : ℕ) : Real.sqrt (d.τ j n) = r₀ n*Real.exp (stop j n) := by
    rw [hτ,cutoffTime_eq_logRadius_sq,Real.sqrt_sq (mul_pos (hr₀ n) (Real.exp_pos (stop j n))).le]
  have hRadiusLe (j n : ℕ) : Real.sqrt (d.τ j n) ≤ (d.L n)⁻¹ := by
    rw [hRadius,hInv]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hAllStop j n).2) (hr₀ n).le
  have hRel (j n : ℕ) : (r₀ n*Real.exp (stop j n))/R n = Real.sqrt (d.τ j n)/(d.L n)⁻¹ := by
    rw [hRadius,hInv]
  have hRel_lim (j : ℕ) : Tendsto (fun n ↦ (r₀ n*Real.exp (stop j n))/R n) atTop (𝓝 (d.η j)) :=
    (d.relativeRadius_lim j).congr (fun n ↦ (hRel j n).symm)
  have hζ := (tendsto_roughThreshold_atTop_zero strength k₀).comp hEll
  have hFloor' : ∀ᶠ n in atTop, 0 ≤ floor n ∧ floor n ≤ z₁ := by
    filter_upwards [hFloor,hζ.eventually_le_const hz₁] with n hn hζn
    exact ⟨hn.1,hn.2.trans hζn⟩
  have hBeforeFloor : ∀ᶠ n in atTop, ∀ w ∈ Icc (roughThreshold strength (L n) k₀) z₁, floor n ≤ w :=
    hFloor.mono fun _ hn _ hw ↦ hn.2.trans hw.1
  have hMode' : if mode then ∀ᶠ n in atTop, 0 ≤ T n-20*Real.log (L n)
      else ∀ᶠ n in atTop, start n=0 ∧ head n=0 := by
    cases mode
    · exact .of_forall hMode
    · exact .of_forall fun n ↦ (hMode n).1
  let Fs (i n : ℕ) := d.coarseLeft D hα R hR i n
  let Ks (i n : ℕ) := d.coarseRight D hα R hR i n
  let Vs (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘
    (physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hHead n).le).operator
  let X (n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) (i : ℕ) := if mode then
    (R n)⁻¹^2*centeredKernelStatistic (μ n)
      (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (Fs i n) (Ks i n) ∘ Vs n) w else
    microscopicGaussianPairing φ WN (ε n) (coupling strength (ε n)) ((R n)⁻¹^2 • (Fs i n*Ks i n)) w.1
  obtain ⟨Cerr,hCerr,hBad⟩ := exists_physicalRareIndexed_reached_bad_events hm hδ hδsmall hα
    (by linarith only [hα']) hc hTailRate le_rfl hz₁ hStrength hK hJ hJ' hH hB hdRare ha ha' hClamp hSize hk₀ φ WN
  obtain ⟨Eerr,hEerr,hBad⟩ := hBad q head (fun n ↦ (hHead n).le) cut hCut ε T C₀ floor hε hε₁ hCutoff
    d D stop mode barη hRad hτ hRel_lim hWin hBeforeFloor hStop (.of_forall hHeadClock) hMicro hCounter hMode'
    (fun j ↦ .of_forall (hAllStop j)) hBands
  have hStartEq (hm't : mode=true) (n : ℕ) : r₀ n*Real.exp (start n) = ρ n := by
    have hMode₀ : ∀ n, 0 ≤ T n-20*Real.log (L n) ∧ r₀ n*Real.exp (start n) = ρ n := by
      simpa only [hm't,if_pos rfl] using hMode
    exact (hMode₀ n).2
  have hModeHyp (hm't : mode=true) (n : ℕ) :=
    physicalOrdinaryReachedWindow_screenedStart_inputs φ WN hm (hr₀ n) hα (hε n) hClamp.le (hρ n)
      strength (C₀ n) (L n) δ a B H tailRate dRare 1 (floor n) z₁ (T n) (start n) hH (q n) (head n)
      (hHead n).le
      ⟨(hHeadClock n).1,(hHeadClock n).2.le.trans_eq (if_neg (hHead n).ne).symm⟩
      (hStartEq hm't n) (hWin n)
  have hR₁ : ∀ᶠ n in atTop, R n ≤ 1 :=
    .of_forall fun n ↦ (hWin n).radius_le_half.trans (by norm_num)
  have hProfile := physicalRareIndexed_mode_profile_inputs hm hδ hα hTailRate hStrength hH hk₀ φ WN
    d D R ε (fun _ ↦ Bclamp) C₀ hε hε₁ hCutoff hR hPeriod (fun _ ↦ hClamp.le) hR₁
    N head (fun n ↦ (hHead n).le) q mode hVariance
  obtain ⟨hInt,hMGF⟩ := hProfile (by
    intro hM
    refine ⟨.of_forall fun n ↦ (hModeHyp hM n).1,fun n ↦ (hModeHyp hM n).2.1,
      .of_forall fun n ↦ (hModeHyp hM n).2.2.1,?_,hCov hM⟩
    filter_upwards [hBeforeFloor,hζ.eventually_le_const hz₁] with n hn hn' x
    have hz' : roughThreshold strength (L n) k₀ ∈ Icc (floor n) z₁ := ⟨hn _ ⟨le_rfl,hn'⟩,hn'⟩
    simpa only [one_mul] using (hModeHyp hM n).2.2.2 x _ hz')
  refine hReached hTailRate le_rfl hz₁ hH ha hRate hzLim hzLim₁ hV hdCost hκ hκ₁ hSob hBudget P φ WN
    hTalenti d L z floor hEll hz hzFloor hStrength hB hk₀ q cut hCut step aStep haStep
    (fun _ ↦ Bclamp) ε C₀ r₀ T (fun _ ↦ hClamp.le) hε hr₀ stop hCutTime hInv hRadius hRadiusLe
    D X Eerr 4 hCerr hbarη hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier hEerr
    (fun n ↦ (hτ₀ n).trans (congrArg (·^2) (hInv n).symm)) hOrder hAdj hWin hFloor' hZ₁ hFail
    (fun j ↦ (hStepLim j).congr (fun n ↦ congrArg ((q n (step j n)).radius/·) (hInv n).symm)) ?_ hInt hMGF
  intro k
  obtain ⟨J',hJ',hErr⟩ := hBad k
  refine ⟨J',hJ',?_⟩
  let ErrSet (uRel : ℕ → ℕ → ℝ) (i : RareWeightedTestIndex) (n : ℕ) :=
    if d.η i.1 < barη then
      {w | Cerr*(uRel i.1 n)^2*(1+|Real.log (uRel i.1 n)|)^4*
        (rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2))
        +Eerr i n < ‖d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j ↦
          (physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hCut j n)).operator w) i n-
          X n w (Encodable.encode i)‖}
    else ∅
  let η₀ (j n : ℕ) := (r₀ n*Real.exp (stop j n))/R n
  let η₁ (j n : ℕ) := Real.sqrt (d.τ j n)/(d.L n)⁻¹
  have hη : η₀ = η₁ := funext (fun j ↦ funext (hRel j))
  filter_upwards [hErr] with n hn
  change μ n (rareWeightedExclusions (ErrSet η₁) k n) ≤ ENNReal.ofReal (Real.exp ((-J')*L n))
  change μ n (rareWeightedExclusions (ErrSet η₀) k n) ≤ ENNReal.ofReal (Real.exp (-(J'*L n))) at hn
  rw [← hη]
  simpa only [neg_mul] using hn

end FixedMass

