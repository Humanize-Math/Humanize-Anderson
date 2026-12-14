import FixedMass.PhysicalRareIndexedReachedBadEvents
import FixedMass.PhysicalRareIndexedModeProfiles
import FixedMass.PhysicalRareScreenedStartInputs
import FixedMass.PhysicalRareWeightedPrefixLift
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The ordinary linear profile and its countable weighted errors apply
to the marked activation event under its original full-schedule law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedIndexedOrdinaryProfilesUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 8200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_indexed_full_ordinary_profiles
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c rate z₁ strength K H B rareRate a Bclamp cost v barη : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hRate : 0 < rate) (hz₁ : 0 < z₁) (hStrength : 0 < strength)
    (hK : 0 ≤ K) (hCost : 0 ≤ cost) (hH : 0 ≤ H) (hB : 16 ≤ B)
    (hRareRate : 0 < rareRate) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hClamp : 0 < Bclamp) (hSize : Bclamp*c^2 ≤ 1/8) (hk₀ : 1 ≤ k₀)
    (hVariance : strength^2 ≤ v)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (d : RareRayleighScales) (D : RareWeightedProbeFamily)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head lower : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n) (hLower : ∀ n, lower n < head n)
    (ε T C₀ floor : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hCutoff : Tendsto ε atTop cutoffFilter) (stop : ℕ → ℕ → ℝ) (mode : Bool) :
    let L n := logCutoff (ε n)
    let r₀ n := c*ε n
    let hr₀ n := mul_pos hc (hε n)
    let R n := r₀ n*Real.exp (T n)
    let hR n := mul_pos (hr₀ n) (Real.exp_pos (T n))
    let start n := max 0 (T n-20*Real.log (L n))
    let ρ n := (L n)^(-(20:ℝ))*R n
    let hρ n := mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε n) (hε₁ n)) _) (hR n)
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let cut (j n : ℕ) := head n-j
    let hCut (j n : ℕ) : cut j n ≤ head n := Nat.sub_le _ _
    let qHead n := q n ∘ Fin.castLE (hHead n)
    let qStart n := qHead n ∘ Fin.castLE (hLower n).le
    let U₀ n := clampedScreeningInitial hClamp.le strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let YY n := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘
      (physicalScreeningOnProduct m hm (U₀ n) (qStart n)).operator
    let Z n w := kernelPair (YY n w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    let ν n := physicalScreeningProductLaw P (L n) (qStart n)
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let U j n := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) ((hCut j n).trans (hHead n))
    (∀ n, d.L n = (R n)⁻¹) →
    (∀ j n, d.τ j n = cutoffTime (r₀ n) (stop j n)) →
    (∀ j n, 0 ≤ stop j n ∧ stop j n ≤ T n) →
    (∀ j, d.η j < barη → ∀ᶠ n in atTop, cut j n < head n ∧ t (cut j n) ≤ stop j n ∧
      stop j n ≤ t (cut j n+1) ∧ stop j n ≤ T n) →
    (∀ n, t (lower n) ≤ start n ∧ start n < t (lower n+1)) →
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
      rate rareRate 1 (floor n) z₁ (T n) (U₀ n) (qHead n)) →
    (∀ᶠ n in atTop, floor n ≤ roughThreshold strength (L n) k₀) →
    Tendsto (fun n => r₀ n/R n) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (r₀ n)^2*|C₀ n| ≤ K*(coupling strength (ε n))^2) →
    (if mode then ∀ n, 0 ≤ T n-20*Real.log (L n) ∧ r₀ n*Real.exp (start n) = ρ n
      else ∀ n, start n = 0 ∧ lower n = 0) →
    (mode = true → Tendsto (fun n => (L n : ℂ)*physicalTestedCovariance (ν n) (Z n) (Z n))
      atTop (𝓝 (v : ℂ))) →
    let q₀ (j n : ℕ) := qHead n ∘ Fin.castLE (hCut j n)
    let ν₀ (j n : ℕ) := physicalScreeningProductLaw P (L n) (q₀ j n)
    let b₀ (j n : ℕ) := Real.exp (stop j n)*r₀ n
    let hb₀ (j n : ℕ) := mul_pos (Real.exp_pos (stop j n)) (hr₀ n)
    let V₁ (j n : ℕ) := effectivePotential (cutoffGreen m ((b₀ j n)^2) hm (pow_pos (hb₀ j n) 2)) ∘
      (physicalScreeningValidOnProduct hm (U₀ n) (q₀ j n)).operator
    let F₁ (j n : ℕ) := physicalRelativeCumulant (ν₀ j n) (mul_pos hα (sq_pos_of_pos (hb₀ j n)))
      (fun _ : Fin 1 => V₁ j n) physicalMeanEndpointOrder
    (∀ j, d.η j < barη → ∃ A₀ D₀ : ℕ → ℝ, Tendsto A₀ atTop (𝓝 0) ∧ Tendsto D₀ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, |physicalNormalizedMean P (L n) m hm (r₀ n) hClamp.le strength (ε n)
        (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n)) (q₀ j n)
        (unitTorusConstantDomain : UnitTorusL2) (C₀ n,stop j n)| ≤ A₀ n ∧
        ordinaryCumulantNorm 1 (b₀ j n) (removeCumulantDiagonal (α*(b₀ j n)^2) (F₁ j n)) ≤ D₀ n) →
    ∃ (Cerr : ℝ) (Eerr : RareWeightedTestIndex → ℕ → ℝ)
      (X : ∀ n, (Ω × (Fin (N n) → UnitTorusCandidate)) → ℕ → ℝ),
      0 ≤ Cerr ∧ (∀ i, d.η i.1 < barη → Tendsto (Eerr i) atTop (𝓝 0)) ∧
      (∀ i, ∃ d₀ > cost, ∀ᶠ n in atTop, M n
        (d.ordinaryWeightedProbeBad D Cerr barη 4 i n (Eerr i n)
          (fun w => d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j => (U j n).operator w) i n)
          (fun w => X n w (Encodable.encode i))) ≤ ENNReal.ofReal (Real.exp (-d₀*L n))) ∧
      (∀ (s : Finset ℕ) (z : s → ℚ) n t,
        Integrable (fun w => Real.exp ((t*L n)*∑ k : s, (z k : ℝ)*X n w k)) (M n)) ∧
      (∀ (s : Finset ℕ) (z : s → ℚ) (t e : ℝ), 0 < e → ∀ᶠ n in atTop,
        mgf (fun w => ∑ k : s, (z k : ℝ)*X n w k) (M n) (t*L n) ≤
          Real.exp ((t^2*(v*‖∑ k : s, (z k : ℝ) • d.weightedLinearDiagonal D hα k‖^2)/2+e)*L n)) := by
  intro L r₀ hr₀ R hR start ρ hρ t cut hCut qHead qStart U₀ YY Z ν M U
    hRad hτ hAllStop hStop hHeadClock hWin hFloor hMicro hCounter hMode hCov
    q₀ ν₀ b₀ hb₀ V₁ F₁ hBands
  let J := cost+1
  have hJ : 0 < J := add_pos_of_nonneg_of_pos hCost zero_lt_one
  have hJ' : cost < J := lt_add_of_pos_right _ zero_lt_one
  have hEll : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hInv (n : ℕ) : (d.L n)⁻¹ = R n := by rw [hRad,inv_inv]
  have hPeriod : Tendsto (fun n => 1/R n) atTop atTop :=
    d.hL.congr (fun n => (hRad n).trans (one_div _).symm)
  have hRadius (j n : ℕ) : Real.sqrt (d.τ j n) = r₀ n*Real.exp (stop j n) := by
    rw [hτ,cutoffTime_eq_logRadius_sq,Real.sqrt_sq (mul_pos (hr₀ n) (Real.exp_pos (stop j n))).le]
  have hRel (j n : ℕ) : (r₀ n*Real.exp (stop j n))/R n = Real.sqrt (d.τ j n)/(d.L n)⁻¹ := by
    rw [hRadius,hInv]
  have hRelLim (j : ℕ) : Tendsto (fun n => (r₀ n*Real.exp (stop j n))/R n) atTop (𝓝 (d.η j)) :=
    (d.relativeRadius_lim j).congr (fun n => (hRel j n).symm)
  have hBeforeFloor : ∀ᶠ n in atTop, ∀ w ∈ Icc (roughThreshold strength (L n) k₀) z₁, floor n ≤ w :=
    hFloor.mono fun _ hn _ hw => hn.trans hw.1
  have hMode' : if mode then ∀ᶠ n in atTop, 0 ≤ T n-20*Real.log (L n)
      else ∀ᶠ n in atTop, start n=0 ∧ lower n=0 := by
    cases mode
    · exact .of_forall hMode
    · exact .of_forall fun n => (hMode n).1
  let Fs (i n : ℕ) := d.coarseLeft D hα R hR i n
  let Ks (i n : ℕ) := d.coarseRight D hα R hR i n
  let MHead n := physicalScreeningProductLaw P (L n) (qHead n)
  let Vs (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘
    (physicalScreeningOnSchedulePrefix m hm (U₀ n) (qHead n) (hLower n).le).operator
  let X (n : ℕ) (w : Ω × (Fin (head n) → UnitTorusCandidate)) (i : ℕ) := if mode then
    (R n)⁻¹^2*centeredKernelStatistic (MHead n)
      (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (Fs i n) (Ks i n) ∘ Vs n) w else
    microscopicGaussianPairing φ WN (ε n) (coupling strength (ε n)) ((R n)⁻¹^2 • (Fs i n*Ks i n)) w.1
  obtain ⟨Cerr,hCerr,hBad⟩ := exists_physicalRareIndexed_reached_bad_events hm hδ hδsmall hα
    hα' hc hRate le_rfl hz₁ hStrength hK hJ hJ' hH hB hRareRate ha ha' hClamp hSize hk₀ φ WN
  obtain ⟨Eerr,hEerr,hBad⟩ := hBad qHead lower (fun n => (hLower n).le) cut hCut ε T C₀ floor hε hε₁ hCutoff
    d D stop mode barη hRad hτ hRelLim hWin hBeforeFloor hStop (.of_forall hHeadClock) hMicro hCounter hMode'
    (fun j => .of_forall (hAllStop j)) hBands
  have hStartEq (hMode' : mode=true) (n : ℕ) : r₀ n*Real.exp (start n) = ρ n := by
    have hMode₀ : ∀ n, 0 ≤ T n-20*Real.log (L n) ∧ r₀ n*Real.exp (start n) = ρ n := by
      simpa only [hMode',if_pos rfl] using hMode
    exact (hMode₀ n).2
  have hModeHyp (hMode' : mode=true) (n : ℕ) :=
    physicalOrdinaryReachedWindow_screenedStart_inputs φ WN hm (hr₀ n) hα (hε n) hClamp.le (hρ n)
      strength (C₀ n) (L n) δ a B H rate rareRate 1 (floor n) z₁ (T n) (start n) hH (qHead n) (lower n)
      (hLower n).le ⟨(hHeadClock n).1,(hHeadClock n).2.le.trans_eq (if_neg (hLower n).ne).symm⟩
      (hStartEq hMode' n) (hWin n)
  have hR₁ : ∀ᶠ n in atTop, R n ≤ 1 :=
    .of_forall fun n => (hWin n).radius_le_half.trans (by norm_num)
  have hProfile := physicalRareIndexed_mode_profile_inputs hm hδ hα hRate hStrength hH hk₀ φ WN
    d D R ε (fun _ => Bclamp) C₀ hε hε₁ hCutoff hR hPeriod (fun _ => hClamp.le) hR₁
    head lower (fun n => (hLower n).le) qHead mode hVariance
  obtain ⟨hInt,hMgf⟩ := hProfile (by
    intro hMode'
    refine ⟨.of_forall fun n => (hModeHyp hMode' n).1,fun n => (hModeHyp hMode' n).2.1,
      .of_forall fun n => (hModeHyp hMode' n).2.2.1,?_,hCov hMode'⟩
    filter_upwards [hBeforeFloor,((tendsto_roughThreshold_atTop_zero strength k₀).comp hEll).eventually_le_const hz₁]
      with n hn hn' x
    have hz' : roughThreshold strength (L n) k₀ ∈ Icc (floor n) z₁ := ⟨hn _ ⟨le_rfl,hn'⟩,hn'⟩
    simpa only [one_mul] using (hModeHyp hMode' n).2.2.2 x _ hz')
  let ErrSet (η : ℕ → ℕ → ℝ) (i : RareWeightedTestIndex) (n : ℕ) := if d.η i.1 < barη then
      {w | Cerr*(η i.1 n)^2*(1+|Real.log (η i.1 n)|)^4*
        (rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2))
        +Eerr i n < ‖d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j =>
          (physicalScreeningOnSchedulePrefix m hm (U₀ n) (qHead n) (hCut j n)).operator w) i n-
          X n w (Encodable.encode i)‖}
    else ∅
  let η₀ (j n : ℕ) := (r₀ n*Real.exp (stop j n))/R n
  let η₁ (j n : ℕ) := Real.sqrt (d.τ j n)/(d.L n)⁻¹
  have hEta : η₀ = η₁ := funext fun j => funext (hRel j)
  have hBad' (k : ℕ) : ∃ J' > cost, ∀ᶠ n in atTop,
      MHead n (rareWeightedExclusions (ErrSet η₁) k n) ≤ ENNReal.ofReal (Real.exp (-J'*L n)) := by
    obtain ⟨J',hJ',hErr⟩ := hBad k
    refine ⟨J',hJ',hErr.mono fun n hn => ?_⟩
    change MHead n (rareWeightedExclusions (ErrSet η₀) k n) ≤ ENNReal.ofReal (Real.exp (-(J'*L n))) at hn
    simpa only [hEta,neg_mul] using hn
  let Xfull (n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) (i : ℕ) :=
    X n (screeningPrefixView (hHead n) w) i
  have hLift := physicalRare_weighted_profiles_lift_from_actual_prefix
    (P := P) (cost := cost) (v := v) (Cerr := Cerr) (barη := barη) hm hα 4 d D q hHead
    cut hCut L U₀ Eerr X
  obtain ⟨hBadFull,hIntFull,hMgfFull⟩ := hLift (by
    simpa only [ErrSet,η₁,RareRayleighScales.ordinaryWeightedProbeBad,neg_mul] using hBad') hInt hMgf
  refine ⟨Cerr,Eerr,Xfull,hCerr,hEerr,?_,hIntFull,hMgfFull⟩
  simpa only [neg_mul] using hBadFull

end FixedMass
