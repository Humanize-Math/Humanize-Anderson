import FixedMass.PhysicalMarkedTerminalHistoryTails
import FixedMass.PhysicalMarkedTerminalScalars
import FixedMass.PhysicalMarkedArityClockPrefix
import FixedMass.PhysicalMarkedRGFromArity
import FixedMass.PhysicalTerminalOrdinaryContinuation
import FixedMass.PhysicalSmallThresholdWeakCutoff
import FixedMass.PhysicalTerminalOrdinaryWeakCutoff

/-! Marked zero mode and projected mean at a reached completed-stage
endpoint on the physical shooting clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 3600 in
theorem exists_eventually_physicalMarkedEarlier_response_and_projected_of_history
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass K Aclip Aband z₁ : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hClip : 0 ≤ Aclip) (hMean : 0 ≤ Aband) (hz₁ : 0 < z₁) (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∃ (p : ℕ) (Cf CY : ℝ), 0 ≤ Cf ∧ 0 ≤ CY ∧ ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g := coupling strength ε
      ∀ (hε : 0 < ε) (C : ℝ), |C| * r₀^2 ≤ Aclip*g^2 →
      let h₀ := mul_pos hc hε
      let S := terminalPhysicalClock c ε
      let Nfull := screeningCount r₀ a (terminalPhysicalRadius ε)
      let qFull := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) h₀ ha B δ
      let s := physicalTerminalShootingClock a S
      let ζ := roughThreshold strength L k₀
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let d := physicalContinuationData P L m hm h₀ hα hClamp.le strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) qFull s (unitTorusConstantDomain : UnitTorusL2)
        Aband tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump C
      zMin ≤ ζ → z₁ ≤ zMax → weakLower ≤ K*ζ → tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < Nfull, rate ≤ rareRate j) →
      ∀ (N : ℕ) (hN₀ : N ≤ Nfull), d.History N → d.MeanPrefix N 0 → d.weakBefore N 0 →
      let T := (N:ℝ)*Real.log a
      let R := r₀*Real.exp T
      let q := qFull ∘ Fin.castLE hN₀
      let μ := physicalScreeningProductLaw P L q
      let init := clampedScreeningInitial hClamp.le strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm init q
      ‖physicalMarkedClockMass μ (r₀ := r₀) hm U.operator T-((1-rgCoefficient*g^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤
        Cf*markedResponseErrorRate strength (4*p) L (terminalPhysicalRadius ε) ∧
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*cutoffTime r₀ T)
        (physicalRelativeCumulant μ (mul_pos hα (cutoffTime_pos h₀ T))
          (fun _ : Fin 1 => effectiveMarked (cutoffGreenLog m hm r₀ T) ∘ U.operator) physicalMeanEndpointOrder)) ≤
        CY*(1+Real.log L)^(2*p)*g^2 := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass K Aclip Aband z₁ k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass₁ hClip hMean hz₁ hk₀ e₃ e₄
  have hB := hB₀.trans hBwidth
  have hBn := (by norm_num : (0:ℝ) ≤ 16).trans hB
  have hkRG := hk₀.trans (Nat.le_succ k₀)
  let G := (5/2)*B*(a/(a-1))+φ.radius/c
  have hG : 0 ≤ G := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hBn) (div_nonneg (zero_lt_one.trans ha).le (sub_nonneg.mpr ha.le)))
    (div_nonneg φ.radius_nonneg hc.le)
  let count := (Real.log a)⁻¹
  have hCount : 0 ≤ count := inv_nonneg.mpr (Real.log_pos ha).le
  let Dβ := 1+Aclip+count
  have hDβ : 0 ≤ Dβ := by dsimp only [Dβ]; have := hClip; positivity
  have hDβ₀ : 1+Aclip ≤ Dβ := le_add_of_nonneg_right hCount
  have hDβ₁ : count ≤ Dβ := le_add_of_nonneg_left (by have := hClip; positivity)
  obtain ⟨Zi,hZi,hOrd⟩ := φ.exists_eventually_physicalOrdinaryPrefix_control W hm hδ hδsmall hα hα' hG hB hc hClamp hSize
    hRate hTailRate hStrength hCrit hBmass₁ hCount hkRG e₃ e₄
  obtain ⟨pOrd,Eo,Yo,Zo,Γo,hEo,hYo,hZo,hΓo,hOrd⟩ := hOrd hClip hMean
  obtain ⟨C₂,L₂,hC₂,hL₂,hMark₂⟩ := φ.exists_physicalMarkedArity_clock_prefix_of_rough (P := P)
    hm hδ hδsmall hα (by linarith) hTailRate le_rfl hz₁ hG hB hRate hc hStrength hDβ
      (k := 1) (by decide) hkRG coarseCovarianceOrder
  obtain ⟨C₃,L₃,hC₃,hL₃,hMark₃⟩ := φ.exists_physicalMarkedArity_clock_prefix_of_rough (P := P)
    hm hδ hδsmall hα (by linarith) hTailRate le_rfl hz₁ hG hB hRate hc hStrength hDβ
      (k := 2) (by decide) hkRG e₃
  obtain ⟨L₁c,L₂c,_,hL₁c,hL₂c,_,hRead⟩ := exists_physicalMarkedOrdinaryClock_readouts hm hα hα'
  obtain ⟨Dnoise,hDn,hNoise⟩ := φ.exists_initialNoiseTest_scale
  let p := pOrd+(3*((k₀+1)+4)+4*5+8)
  have hp : pOrd ≤ p := Nat.le_add_right _ _
  have hp₂ : (1+1)*((k₀+1)+4)+4*(2*1+1)+8 ≤ 2*p := by dsimp only [p]; omega
  have hp₃ : (2+1)*((k₀+1)+4)+4*(2*2+1)+8 ≤ 2*p := by dsimp only [p]; omega
  have hBmass : 0 ≤ Bmass := (inv_nonneg.mpr (discriminant_pos hStrength hCrit).le).trans hBmass₁.le
  have hΓon : 0 ≤ Γo := zero_le_one.trans hΓo
  let Kclip := (1+Aclip)^2+Aclip
  let Kinit := 2*Aclip+5*(c^4*Dnoise^2+Aclip^2)
  let Kcov := Eo*Real.exp (2*rgCoefficient*Bmass*strength^2)
  let Kq₁ := L₁c*Aband+Yo*Γo
  let Kz := Zi+Zo*Γo^2
  let Kq₂ := L₂c*Bmass+Kz
  have hKclip : 0 ≤ Kclip := by dsimp only [Kclip]; positivity
  have hKinit : 0 ≤ Kinit := by dsimp only [Kinit]; positivity
  have hKcov : 0 ≤ Kcov := mul_nonneg hEo (Real.exp_nonneg _)
  have hKq₁ : 0 ≤ Kq₁ := add_nonneg (mul_nonneg hL₁c hMean) (mul_nonneg hYo hΓon)
  have hKz : 0 ≤ Kz := add_nonneg hZi (mul_nonneg hZo (sq_nonneg _))
  have hKq₂ : 0 ≤ Kq₂ := add_nonneg (mul_nonneg hL₂c hBmass) hKz
  let A := 1+Kclip+Kinit+Kcov+Kq₁+Kq₂+Kz+C₂+C₃+Aband+Bmass+Γo
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hKclip,hKinit,hKcov,hKq₁,hKq₂,hKz,hC₂,hC₃,hMean,hBmass,hΓon]
  have hAAll : Kclip ≤ A ∧ Kinit ≤ A ∧ Kcov ≤ A ∧ Kq₁ ≤ A ∧ Kq₂ ≤ A ∧ Kz ≤ A ∧
      C₂ ≤ A ∧ C₃ ≤ A ∧ Aband ≤ A ∧ Bmass ≤ A ∧ Γo ≤ A := by
    dsimp only [A]
    repeat' constructor
    all_goals linarith only [hKclip,hKinit,hKcov,hKq₁,hKq₂,hKz,hC₂,hC₃,hMean,hBmass,hΓon]
  obtain ⟨hAc,hAi,hAv,hAq₁,hAq₂,hAz,hA₂,hA₃,hAb,hAm,hAΓ⟩ := hAAll
  obtain ⟨Cf,CY,Lf,hCf,hCY,hLf,hRG⟩ := φ.exists_physicalMarkedRG_reference_and_projected_of_arities_radius_bound
    (P := P) hm hδ hδsmall hα hα' hG hB hRate hc hA hStrength (discriminant_pos hStrength hCrit) p
  have hεLim : Tendsto (fun ε : ℝ => ε) cutoffFilter (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hε₁ := hεLim.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  have hClear : ∀ᶠ ε in cutoffFilter, ε*(2*(φ.radius+3)) < 1 :=
    ((by simpa only [zero_mul] using hεLim.mul_const (2*(φ.radius+3))) :
      Tendsto (fun ε => ε*(2*(φ.radius+3))) cutoffFilter (𝓝 0)).eventually_lt_const (by norm_num)
  have hrInit : Tendsto (fun ε => 2*((1+α)*(c*ε)^2)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using ((((hεLim.const_mul c).pow 2).const_mul (1+α)).const_mul 2)
  have hClipSmall : Tendsto (fun ε => Aclip*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul Aclip
  have hZsmall := ((tendsto_roughThreshold_atTop_zero strength (k₀+1)).comp tendsto_logCutoff_atTop).eventually_le_const hz₁
  have hgSmall := (coupling_tendsto_real_cutoff_zero strength).eventually_le_const (by norm_num : (0:ℝ) < 1)
  have hFsmall := tendsto_terminalPhysicalRadius_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  have hWidth := hGap hBwidth φ W hc ha hα hClamp.le hStep hSize strength
  have hGeo := eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hBn hStep
  have hReach := eventually_physicalTerminalSchedule_prefix_reach φ hc ha hα hδ hBn hStep
  refine ⟨p,Cf,CY,hCf,hCY,?_⟩
  filter_upwards [hOrd,hWidth,hGeo,hReach,hε₁,hClear,hgSmall,hFsmall,hZsmall,
    hrInit.eventually_le_const (by norm_num : (0:ℝ) < 1),hClipSmall.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    tendsto_logCutoff_atTop.eventually_ge_atTop (max 1 (max Lf (max L₂ L₃))),
    eventually_physicalMarked_jump_budget hStrength hCount,
    eventually_physicalOrdinary_rgThreshold_covers hStrength.le hz₁ K k₀]
    with ε hOrd hWidth hGeo hReach hε₁ hClear hg₁ hFsmall hZsmall hInitTime hClampB hL hDrop hζRG
  intro r₀ L g hε₀ C hClipped h₀ S Nfull qFull s ζ₀ tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump d hMin hUpper hLower hTailC hTailW hRareRate N hN₀ hHistory hMean₀ hWeak₀
    T Rout q₀ μout init Uout
  let ζ := roughThreshold strength L (k₀+1)
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let r (v : ℝ) := Real.exp v*r₀
  let hr (v : ℝ) := mul_pos (Real.exp_pos v) h₀
  let ht (v : ℝ) := mul_pos hα (cutoffTime_pos h₀ v)
  let fallback : ScreeningRadius := ⟨r₀,h₀,B*r₀,δ⟩
  let Q := physicalScreeningPrefixes q₀ fallback
  let Qfull := physicalScreeningPrefixes qFull fallback
  let next (j : ℕ) := if j=N then T else t (j+1)
  let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
  let valid (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
  let V (j : ℕ) := ordinaryEffectivePath hm r₀ (valid j).operator
  let J (j : ℕ) (v : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ v) ∘ (valid j).operator
  have hQ (j : ℕ) (hj : j≤N) : Q j=Qfull j := by
    rw [show Q j=_ from physicalScreeningPrefixes_of_le q₀ fallback hj,
      show Qfull j=_ from physicalScreeningPrefixes_of_le qFull fallback (hj.trans hN₀)]
    funext k
    exact congrArg qFull (Fin.ext rfl)
  have hQn : Q N=q₀ := by
    rw [show Q N=_ from physicalScreeningPrefixes_of_le q₀ fallback le_rfl]
    funext i
    exact congrArg q₀ (Fin.ext rfl)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hg : 0 ≤ g := div_nonneg hStrength.le (Real.sqrt_nonneg _)
  have hGS : strength*L^(-1/2:ℝ) = g := (coupling_eq_logCutoff_rpow hLp.le).symm
  obtain ⟨hInitialR,hFinalR,hHalfFull,hRFull,hπFull,_,hTimeFull,htm,hZero,hFull,hFull',hSL,hFullCount,
    hFullPrefix,hFullRadius,hFullRatio,hFullGeom⟩ := hGeo hε₀
  have hN : t N ≤ T := le_rfl
  have hN' : T ≤ t (N+1) := htm.monotone (Nat.le_succ N)
  have hTS : T ≤ S := (htm.monotone hN₀).trans hFull
  have hTL : T ≤ L := hTS.trans hSL
  have hRle : r T ≤ terminalPhysicalRadius ε :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hTS) h₀.le).trans_eq hFinalR
  have hNcount' : (N:ℝ) ≤ count*L := (Nat.cast_le.mpr hN₀).trans
    (hFullCount.trans_eq (by dsimp only [count]; rw [div_eq_mul_inv,mul_comm]))
  have hPrefix (i : ℕ) (hi : i<N) : Q (i+1) ∘ Fin.castSucc = Q i := by
    rw [hQ (i+1) hi,hQ i hi.le]
    exact hFullPrefix i (hi.trans_le hN₀)
  have hRadius (i : ℕ) (hi : i<N) : (Q (i+1) (Fin.last i)).radius = r (t (i+1)) := by
    rw [hQ (i+1) hi]
    exact hFullRadius i (hi.trans_le hN₀)
  have hRatio (i : ℕ) (hi : i≤N) : (r (next i))^2 ≤ (1+δ/2)*(r (t i))^2 := by
    by_cases h : i=N
    · subst i
      simpa only [next,if_pos rfl] using
        (le_mul_of_one_le_left (sq_nonneg (r T)) (le_add_of_nonneg_right (half_pos hδ).le))
    · have hlt : i < Nfull := (lt_of_le_of_ne hi h).trans_le hN₀
      have hh := hFullRatio i hlt.le
      change (r (if i=Nfull then S else t (i+1)))^2 ≤ (1+δ/2)*(r (t i))^2 at hh
      simpa only [next,if_neg h,if_neg hlt.ne] using hh
  have hTerm := hClipped.trans hClampB
  have hPost (i : ℕ) (hi : i≤N) (ω) :
      physicalScreeningGapAt m hm (hr (t i)) (3*δ) ((valid i).operator ω) := by
    change physicalScreeningGapAt m hm (hr (t i)) (3*δ) ((physicalScreeningValidOnProduct hm init (Q i)).operator ω)
    rw [hQ i hi]
    exact (hWidth hε₀ C hTerm).1 i (hi.trans hN₀) ω
  have hGeom (i : ℕ) (hi : i<N) :
      2*Real.pi*(Q (i+1) (Fin.last i)).radius ≤ 1 ∧ 4*(α*(Q (i+1) (Fin.last i)).radius^2) ≤ 1 ∧
      (Q (i+1) (Fin.last i)).width = B*(Q (i+1) (Fin.last i)).radius ∧ (Q (i+1) (Fin.last i)).width ≤ 8 ∧
      0 < (Q (i+1) (Fin.last i)).delta ∧ screeningScheduleInputReach (Q (i+1))+ε*φ.radius ≤
        G*(Q (i+1) (Fin.last i)).radius := by
    rw [hQ (i+1) hi]
    exact hFullGeom i (hi.trans_le hN₀)
  have hReach' (i : ℕ) (hi : i≤N) : screeningScheduleInputReach (Q i)+ε*φ.radius ≤ G*r (t i) := by
    rw [hQ i hi]
    exact (hReach hε₀).2 i (hi.trans hN₀)
  have hZeroTime : s N+(s (N+1)-s N)*(0:ℝ) = T := by
    simpa only [mul_zero,add_zero] using physicalTerminalShootingClock_eq_at_prefix ha.le hFull hN₀
  have hWeak : ∀ v ∈ Icc (0:ℝ) 0, d.weakBefore N v := by
    intro v hv
    simpa only [le_antisymm hv.2 hv.1] using hWeak₀
  have hBounds (z : ℝ) (hz : z ∈ Icc ζ z₁) :=
    physicalContinuationData_geometric_prefix_bounds P φ W hLp.le hm h₀ hα hClamp.le ha strength C qFull fallback
      hFull hFull'.le Aband tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump hN₀
      (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      ⟨(hMin.trans hζRG.1).trans hz.1,hz.2.trans hUpper⟩ ((hLower.trans hζRG.2.1).trans hz.1) hTailC hTailW
      (fun j hj => hRareRate j (hj.trans_le hN₀)) hHistory hMean₀ hWeak
  have hMeanAll (i : ℕ) (hi : i≤N) (v : ℝ) (hv : v ∈ Icc (t i) (next i)) :
      |physicalNormalizedMean P L m hm r₀ hClamp.le strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        (Q i) (unitTorusConstantDomain : UnitTorusL2) (C,v)| ≤ Aband*g^2 := by
    rw [hQ i hi]
    exact ((hBounds ζ ⟨le_rfl,hZsmall⟩).1 i hi v (by rwa [hZeroTime])).2
  have hTailAll (i : ℕ) (hi : i≤N) (v : ℝ) (hv : v ∈ Icc (t i) (next i))
      (z : ℝ) (hz : z ∈ Icc ζ z₁) : physicalOrdinaryRoughTail P L m hm h₀ hα init (Q i) v z ≤
        Real.exp (-(tailRate*L*z^2)) := by
    rw [hQ i hi]
    exact ((hBounds z hz).1 i hi v (by rwa [hZeroTime])).1
  have hRare (i : ℕ) (hi : i<N) :
      (μ i) {ω | screeningEnergy m hm (Q (i+1) (Fin.last i)) (physicalScreeningOnProduct m hm init (Q i))
        ω 0 < 5*(Q (i+1) (Fin.last i)).delta} ≤ ENNReal.ofReal (Real.exp (-(rate*L))) := by
    dsimp only [μ]
    rw [hQ i hi.le,hQ (i+1) hi]
    exact (hBounds ζ ⟨le_rfl,hZsmall⟩).2 i hi
  have hHalfR := hRle.trans hFsmall
  have hHalf : (r T)^2 ≤ 1/2 := (pow_le_pow_left₀ (hr T).le hHalfR 2).trans (by norm_num)
  have hrT := hRle.trans hRFull
  have hπR := (mul_le_mul_of_nonneg_left hRle (by positivity : 0 ≤ 2*Real.pi)).trans hπFull
  have hTimeR := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hr T).le hRle 2) hα.le) (by norm_num : (0:ℝ) ≤ 4)).trans hTimeFull
  have hOrd' := hOrd hε₀ C hClipped N Q t htm hZero (S := T) hN hTS hNcount' hHalf
    hrT hπR hTimeR hPrefix hRadius hRatio hPost hReach' hGeom hRare
    (fun i hi s hs => hTailAll i hi s hs ζ ⟨le_rfl,hZsmall⟩) hMeanAll
  have hStepLen : Real.log a ≤ Real.log (4/3) := by
    apply Real.log_le_log (zero_lt_one.trans ha)
    nlinarith only [hStep,hδsmall,ha,sq_nonneg (a-4/3)]
  have hLen (i : ℕ) (hi : i≤N) : next i-t i ≤ Real.log (4/3) := by
    have hStep0 : t (i+1)-t i = Real.log a := by dsimp only [t]; push_cast; ring
    have h : next i ≤ t (i+1) := by
      by_cases he : i=N
      · subst i; exact (if_pos rfl).le.trans hN'
      · exact (if_neg he).le
    exact (sub_le_sub_right h _).trans (hStep0.le.trans hStepLen)
  have hStages (i : Fin N) : (q₀ i).radius = r (t (i.val+1)) ∧ (q₀ i).width = B*(q₀ i).radius ∧
      (q₀ i).width ≤ 8 ∧ 0 < (q₀ i).delta := by
    have hEq : Q (i.val+1) (Fin.last i.val) = q₀ i := by
      rw [show Q (i.val+1)=_ from physicalScreeningPrefixes_of_le q₀ fallback i.isLt]
      exact congrArg q₀ (Fin.ext rfl)
    rw [← hEq]
    exact ⟨hRadius i.val i.isLt,(hGeom i.val i.isLt).2.2.1,(hGeom i.val i.isLt).2.2.2.1,(hGeom i.val i.isLt).2.2.2.2.1⟩
  have hLast (i : ℕ) (hi : i<N) : Q (i+1) (Fin.last i) = q₀ ⟨i,hi⟩ := by
    rw [show Q (i+1)=_ from physicalScreeningPrefixes_of_le q₀ fallback hi]
    exact congrArg q₀ (Fin.ext rfl)
  have hRare' (i : ℕ) (hi : i<N) :
      (μ i) {ω | screeningEnergy m hm (q₀ ⟨i,hi⟩) (physicalScreeningOnProduct m hm init (Q i))
        ω 0 < 5*(q₀ ⟨i,hi⟩).delta} ≤ ENNReal.ofReal (Real.exp (-(rate*L))) := by
    rw [← hLast i hi]
    exact hRare i hi
  have hPost' (i : ℕ) (hi : i≤N) (ω) :
      physicalScreeningGapAt m hm (mul_pos h₀ (Real.exp_pos (t i))) (3*δ) ((valid i).operator ω) := by
    let F (b : {x : ℝ // 0 < x}) := physicalScreeningGapAt m hm b.property (3*δ) ((valid i).operator ω)
    have hRadii : (⟨r₀*Real.exp (t i),mul_pos h₀ (Real.exp_pos (t i))⟩ : {x : ℝ // 0 < x}) =
        ⟨r (t i),hr (t i)⟩ := Subtype.ext (mul_comm _ _)
    exact (congrArg F hRadii).mpr (hPost i hi ω)
  have hNoise' := hNoise ε hε₀ hClear
  have hInit := markedTerminal_initial_budgets (L := L) φ W hm hc hClamp.le hε₀ hStrength hSize hTerm hClip hg₁ hClipped (Q 0) Dnoise hNoise'
  have hβ : g+r₀^2*|C| ≤ Dβ*(strength*L^(-1/2:ℝ)) := by rw [hGS]; exact hInit.1.trans (mul_le_mul_of_nonneg_right hDβ₀ hg)
  have hCount' := hNcount'.trans (mul_le_mul_of_nonneg_right hDβ₁ hLp.le)
  have hMark₂' := hMark₂ W q₀ fallback t htm.monotone (T := T) (L := L) (counterterm := C) hClamp.le hε₀ hZero hN
    ((le_max_left L₂ L₃).trans ((le_max_right Lf _).trans ((le_max_right 1 _).trans hL))) hZsmall hε₁ hClear hSize hTerm
    hβ hCount' (by simpa only [r,r₀,mul_comm (c*ε)] using hHalfR) (by simpa only [r,r₀,mul_comm (c*ε)] using hπR)
    (by simpa only [r,r₀,mul_comm (c*ε)] using hTimeR) (by simpa only [r,r₀,mul_comm (c*ε)] using hStages) hLen
    (fun i hi => by simpa only [r₀,t,mul_comm (c*ε)] using hReach' i hi)
    (fun i hi => by simpa only [r,r₀,t,T,next,mul_comm (c*ε)] using hRatio i hi)
    hPost' hTailAll hRare'
  have hMark₃' := hMark₃ W q₀ fallback t htm.monotone (T := T) (L := L) (counterterm := C) hClamp.le hε₀ hZero hN
    ((le_max_right L₂ L₃).trans ((le_max_right Lf _).trans ((le_max_right 1 _).trans hL))) hZsmall hε₁ hClear hSize hTerm
    hβ hCount' (by simpa only [r,r₀,mul_comm (c*ε)] using hHalfR) (by simpa only [r,r₀,mul_comm (c*ε)] using hπR)
    (by simpa only [r,r₀,mul_comm (c*ε)] using hTimeR) (by simpa only [r,r₀,mul_comm (c*ε)] using hStages) hLen
    (fun i hi => by simpa only [r₀,t,mul_comm (c*ε)] using hReach' i hi)
    (fun i hi => by simpa only [r,r₀,t,T,next,mul_comm (c*ε)] using hRatio i hi)
    hPost' hTailAll hRare'
  let l := 1+Real.log L
  let Γ := l^(2*p)
  have hl : 1 ≤ l := by dsimp only [l]; linarith only [Real.log_nonneg hL₁]
  have hΓ : 1 ≤ Γ := one_le_pow₀ hl
  have hΓn : 0 ≤ Γ := zero_le_one.trans hΓ
  have hΓOrd : l^pOrd ≤ Γ := pow_le_pow_right₀ hl (by omega)
  have hΓOrd₂ : (l^pOrd)^2 ≤ Γ := by rw [← pow_mul]; exact pow_le_pow_right₀ hl (by omega)
  have hg₂ : g^2 = strength^2/L := by exact coupling_sq_eq_of_logCutoff_nonneg (show 0 ≤ logCutoff ε from hLp.le)
  have hExp (s : ℝ) (hs : s ≤ T) : Real.exp ((2*rgCoefficient*(Bmass*g^2))*s) ≤ Real.exp (2*rgCoefficient*Bmass*strength^2) := by
    have hrg : 0 ≤ rgCoefficient := by rw [rgCoefficient_eq_heatContraction]; have := heatContractionConstant_pos; positivity
    have hLg : g^2*s ≤ strength^2 := (mul_le_mul_of_nonneg_left (hs.trans hTL) (sq_nonneg g)).trans_eq
      (by rw [hg₂,div_mul_cancel₀ _ hLp.ne'])
    apply Real.exp_le_exp.mpr
    calc
      _ = (2*rgCoefficient*Bmass)*(g^2*s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLg (by positivity)
  have hDrop₀ := hDrop N hNcount'
  have hMargin := physicalMarkedTerminal_coeff_margin hStrength hLp hTL
  have hInitY := hInit.2.1.trans (mul_le_mul_of_nonneg_right hAc (sq_nonneg _))
  have hInitj := hInit.2.2.trans (mul_le_mul_of_nonneg_right hAi (sq_nonneg _))
  have hRG' := hRG W (L := L) hε₀ hClamp.le ((le_max_left Lf _).trans ((le_max_right 1 _).trans hL)) C
    hε₁ hClear hSize hTerm N Q t htm.monotone (T := T) hZero hN hTL (terminalPhysicalRadius ε)
    (by simpa only [r,r₀,mul_comm (c*ε)] using hRle) (hGS.symm ▸ hg₁) hMargin
    (by rw [hGS]; exact hDrop₀.1) hDrop₀.2 (by rw [hGS]; exact hInitY) (by rw [hGS]; exact hInitj)
    (by simpa only [r,r₀,mul_comm (c*ε)] using hHalfR) (by simpa only [r,r₀,mul_comm (c*ε)] using hπR)
    (by simpa only [r,r₀,mul_comm (c*ε)] using hTimeR) hInitTime hPrefix
    (fun i hi => by simpa only [r₀,t,mul_comm (c*ε)] using hRadius i hi)
    (fun i hi => by simpa only [r,r₀,t,T,next,mul_comm (c*ε)] using hRatio i hi)
    hPost' hGeom hRare
  have hArity (i : ℕ) (hi : i≤N) (s : ℝ) (hs : s ∈ Icc (t i) (next i)) := by
    have hs₀ : 0 ≤ s := (show 0 ≤ t i by rw [← hZero]; exact htm.monotone (Nat.zero_le i)).trans hs.1
    have hNext : next i ≤ T := by
      rcases hi.lt_or_eq with hi' | hi'
      · exact (if_neg hi'.ne).le.trans ((htm.monotone (Nat.succ_le_of_lt hi')).trans hN)
      · subst i; exact (if_pos rfl).le
    have hRad : r (next i) ≤ r T := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hNext) h₀.le
    have hRead' := hRead φ W h₀ hε₀ hClamp.le hδ strength C L (Q i)
      (by simpa only [r,r₀,mul_comm (c*ε)] using (pow_le_pow_left₀ (hr _).le hRad 2).trans hHalf)
      (by simpa only [r,r₀,t,T,next,mul_comm (c*ε)] using hRatio i hi) (hPost' i hi) hs
    obtain ⟨hb,hCov,_,hq₃,_,hY,hZ⟩ := hOrd' i hi s hs
    have hb₀ : ‖physicalArityFullMass (μ i) (mul_pos hα (sq_pos_of_pos (hr T)))
        (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm init (Q i)).operator s) 2‖ ≤ Bmass*g^2 :=
      hb.le.trans (sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hBmass₁.le) (by norm_num)) (sq_nonneg _)))
    have hCov' := hCov.trans (mul_le_mul_of_nonneg_left (hExp s (hs.2.trans hNext)) (by
      have h := hLp.le
      dsimp only [covarianceClockErrorRate]
      positivity))
    exact And.intro hRead' (And.intro hb₀ (And.intro hCov' (And.intro hq₃ (And.intro hY (And.intro hZ hs₀)))))
  have hProof := hRG' (fun i hi s hs => by
    obtain ⟨hh,hb,hCov,hq₃,hY,hZ,hs₀⟩ := hArity i hi s hs
    have hM₂ := hMark₂' i hi s hs
    have hM₃ := hMark₃' i hi s hs
    have hEnv (k k' : ℕ) {D : ℝ} (_hD : 0 ≤ D) (hDA : D ≤ A) (hk : k≤2*p) :
        D*l^k*g^k' ≤ A*Γ*g^k' :=
      mul_le_mul_of_nonneg_right (mul_le_mul hDA (pow_le_pow_right₀ hl hk)
        (pow_nonneg (zero_le_one.trans hl) _) (zero_le_one.trans hA)) (pow_nonneg hg _)
    have hMeanN := hMeanAll i hi s hs
    have haBand := hh.1.symm ▸ hMeanN
    let aV := (r s)^2*‖physicalArityFullMass (μ i) (ht s) (V i s) 1‖
    let bV := physicalArityFullMass (μ i) (ht s) (V i s) 2
    let bR := physicalArityFullMass (μ i) (mul_pos hα (sq_pos_of_pos (hr T)))
      (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm init (Q i)).operator s) 2
    let Y := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
      (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 1 => V i s) physicalMeanEndpointOrder))
    let Z := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
      (physicalRelativeCumulant (μ i) (ht s) (fun _ : Fin 2 => V i s) coarseCovarianceOrder))
    have haV : aV ≤ Aband*g^2 := by simpa only [aV,r,r₀,mul_comm (c*ε)] using haBand
    have hbEq : bR=bV := (hh.2.2.2.2 (mul_pos hα (sq_pos_of_pos (hr T)))).2.1
    have hbV : ‖bV‖ ≤ Bmass*g^2 := by rw [← hbEq]; exact hb
    have hZold : Z ≤ Zi*g^2*Real.exp (-2*s)+Zo*(Γo*l^pOrd)^2*g^4 := hZ
    have hZnew : Z ≤ Zi*g^2*Real.exp (-2*s)+(Zo*Γo^2)*Γ*g^4 := by
      refine hZold.trans (add_le_add_left ?_ _)
      rw [mul_pow]
      calc
        _ = (Zo*Γo^2)*(l^pOrd)^2*g^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓOrd₂
          (mul_nonneg hZo (sq_nonneg Γo))) (pow_nonneg hg 4)
    have hZsum : Z ≤ A*Γ*(g^4+g^2*Real.exp (-2*s)) := by
      have hZ₀ : Zi ≤ A := (le_add_of_nonneg_right (mul_nonneg hZo (sq_nonneg Γo))).trans hAz
      have hZ₁ : Zo*Γo^2 ≤ A := (le_add_of_nonneg_left hZi).trans hAz
      have hAΓ' : A ≤ A*Γ := le_mul_of_one_le_right (zero_le_one.trans hA) hΓ
      have h₀ : Zi*g^2*Real.exp (-2*s) ≤ (A*Γ)*g^2*Real.exp (-2*s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hZ₀.trans hAΓ') (sq_nonneg g)) (Real.exp_nonneg _)
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ₁ hΓn) (pow_nonneg hg 4)
      exact hZnew.trans ((add_le_add h₀ h₁).trans_eq (by ring))
    have hYold : Y ≤ Yo*(Γo*l^pOrd)*g^2 := hY
    have hYnew : Y ≤ (Yo*Γo)*Γ*g^2 := by
      exact hYold.trans ((show Yo*(Γo*l^pOrd)*g^2 = (Yo*Γo)*l^pOrd*g^2 by ring).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓOrd (mul_nonneg hYo hΓon)) (sq_nonneg _)))
    have hLift : g^2 ≤ Γ*g^2 := le_mul_of_one_le_left (sq_nonneg _) hΓ
    have hZb : Z ≤ Kz*Γ*g^2 := by
      have hExp₀ : Real.exp (-2*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs₀])
      have hg₄ : g^4 ≤ g^2 := pow_le_pow_of_le_one hg hg₁ (by decide : 2 ≤ 4)
      refine hZnew.trans ?_
      have h₀ := (mul_le_of_le_one_right (show 0 ≤ Zi*g^2 by positivity) hExp₀).trans (mul_le_mul_of_nonneg_left hLift hZi)
      have h₁ := mul_le_mul_of_nonneg_left hg₄ (show 0 ≤ Zo*Γo^2*Γ by positivity)
      exact (add_le_add h₀ h₁).trans_eq (by dsimp only [Kz]; ring)
    have hLow₁ : physicalArityProfile (μ i) (ht s) (V i s) (r s) 8 1 ≤ ENNReal.ofReal (L₁c*aV+Y) := by
      simpa only [aV,Y,r,r₀,mul_comm (c*ε)] using hh.2.2.1
    have hLow₂ : physicalArityProfile (μ i) (ht s) (V i s) (r s) 8 2 ≤ ENNReal.ofReal (L₂c*‖bV‖+Z) := by
      simpa only [bV,Z,r,r₀,mul_comm (c*ε)] using hh.2.2.2.1
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have hRef : covarianceClockReference strength L s = g^2/(1-rgCoefficient*g^2*s) := by
        rw [covarianceClockReference,varianceFlow,hg₂]
        have hDen : strength^2/lambdaCritical^2*(s/L) = rgCoefficient*(strength^2/L)*s := by
          rw [rgCoefficient_eq]
          simp only [div_eq_mul_inv]
          ring
        rw [hDen]
        simp only [div_eq_mul_inv]
        ring
      have hP : covarianceClockErrorRate strength (2*pOrd) L (terminalPhysicalRadius ε) ≤
          covarianceClockErrorRate strength (4*p) L (terminalPhysicalRadius ε) :=
        covarianceClockErrorRate_mono_exponent hStrength.le hL₁ (by omega)
      have hCov₀ := hCov.trans_eq (show Eo*covarianceClockErrorRate strength (2*pOrd) L (terminalPhysicalRadius ε)*
          Real.exp (2*rgCoefficient*Bmass*strength^2) =
          Kcov*covarianceClockErrorRate strength (2*pOrd) L (terminalPhysicalRadius ε) by dsimp only [Kcov]; ring)
      have hCov₁ := hCov₀.trans (mul_le_mul hAv hP (by dsimp only [covarianceClockErrorRate]; positivity) (zero_le_one.trans hA))
      rw [hGS,← hRef]
      let E (b : {x : ℝ // 0 < x}) : Prop :=
        ‖physicalArityFullMass (μ i) (mul_pos hα (sq_pos_of_pos b.property))
          (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm init (Q i)).operator s) 2-
          (covarianceClockReference strength L s:ℂ)‖ ≤
          A*covarianceClockErrorRate strength (4*p) L (terminalPhysicalRadius ε)
      have hRise : E ⟨r T,hr T⟩ := hCov₁
      have hRT : (⟨r T,hr T⟩ : {x : ℝ // 0 < x}) =
          ⟨r₀*Real.exp T,mul_pos h₀ (Real.exp_pos T)⟩ := Subtype.ext (mul_comm _ _)
      exact (congrArg E hRT).mp hRise
    · rw [hGS]
      simpa only [aV,r,r₀,mul_comm (c*ε)] using haV.trans (mul_le_mul_of_nonneg_right hAb (sq_nonneg _))
    · rw [hGS]
      let E (b : {x : ℝ // 0 < x}) : Prop :=
        ‖physicalArityFullMass (μ i) (mul_pos hα (sq_pos_of_pos b.property))
          (ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm init (Q i)).operator s) 2‖ ≤ A*g^2
      have hRise : E ⟨r T,hr T⟩ := hb.trans (mul_le_mul_of_nonneg_right hAm (sq_nonneg _))
      have hRT : (⟨r T,hr T⟩ : {x : ℝ // 0 < x}) =
          ⟨r₀*Real.exp T,mul_pos h₀ (Real.exp_pos T)⟩ := Subtype.ext (mul_comm _ _)
      exact (congrArg E hRT).mp hRise
    · simpa only [Z,r,r₀,mul_comm (c*ε),hGS] using hZsum
    · have hOrd₁ := mul_le_mul_of_nonneg_left (haV.trans (mul_le_mul_of_nonneg_left hLift hMean)) hL₁c
      have h := (add_le_add hOrd₁ hYnew).trans_eq (show _ = Kq₁*Γ*g^2 by dsimp only [Kq₁]; ring)
      have hh := hLow₁.trans (ENNReal.ofReal_le_ofReal (h.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAq₁ hΓn) (sq_nonneg _))))
      simpa only [r,r₀,mul_comm (c*ε),hGS] using hh
    · have hOrd₂ := mul_le_mul_of_nonneg_left (hbV.trans (mul_le_mul_of_nonneg_left hLift hBmass)) hL₂c
      have h := (add_le_add hOrd₂ hZb).trans_eq (show _ = Kq₂*Γ*g^2 by dsimp only [Kq₂]; ring)
      have hh := hLow₂.trans (ENNReal.ofReal_le_ofReal (h.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAq₂ hΓn) (sq_nonneg _))))
      simpa only [r,r₀,mul_comm (c*ε),hGS] using hh
    · simpa only [r,r₀,mul_comm (c*ε),hGS] using hq₃.trans (ENNReal.ofReal_le_ofReal (hEnv pOrd 4 hΓon hAΓ (by omega)))
    · rw [hGS] at hM₂ ⊢
      exact hM₂.trans (ENNReal.ofReal_le_ofReal (hEnv _ 2 hC₂ hA₂ hp₂))
    · rw [hGS] at hM₃ ⊢
      exact hM₃.trans (ENNReal.ofReal_le_ofReal (hEnv _ 3 hC₃ hA₃ hp₃)))
  have hResult := hProof
  change (‖physicalMarkedClockMass (μ N) (r₀ := r₀) hm (valid N).operator T-
    ((1-rgCoefficient*(strength*L^(-1/2:ℝ))^2*T)^(-(1/4:ℝ)):ℝ)‖ ≤
    Cf*markedResponseErrorRate strength (4*p) L (terminalPhysicalRadius ε)) ∧
    scaledCumulantNorm 0 Rout (removeCumulantDiagonal (α*cutoffTime r₀ T)
      (physicalRelativeCumulant (μ N) (ht T) (fun _ : Fin 1 => J N T) physicalMeanEndpointOrder)) ≤
      CY*(1+Real.log L)^(2*p)*(strength*L^(-1/2:ℝ))^2 at hResult
  rw [hGS] at hResult
  dsimp only [μ,valid,J] at hResult
  rw [hQn] at hResult
  exact hResult

end FixedMass
