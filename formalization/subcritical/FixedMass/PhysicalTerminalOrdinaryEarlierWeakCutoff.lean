import FixedMass.PhysicalTerminalOrdinaryWeakCutoff
import FixedMass.PhysicalPointEarlierContinuation

/-! Earlier ordinary covariance and mean windows on the physical prefix.
The ordinary hierarchy reads the enlarged logarithmic threshold while the
continuation history and its specified endpoint remain the same. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalTerminalOrdinaryEarlier_control_on_prefix_weak_cutoff
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass K : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∀ {Aclip Aband : ℝ}, 0 ≤ Aclip → 0 ≤ Aband →
      ∃ (j₀ : ℕ) (D E₀ : ℝ), 0 ≤ D ∧ 0 ≤ E₀ ∧ ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g := coupling strength ε
      let R := terminalPhysicalRadius ε
      let S := terminalPhysicalClock c ε
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * r₀^2 ≤ Aclip*g^2 →
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let hr₀ := mul_pos hc hε
      let n := screeningCount r₀ a R
      let q := geometricScreeningSteps (rFinal := R) hr₀ ha B δ
      let s := physicalTerminalShootingClock a S
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let Q := physicalScreeningPrefixes q ⟨r₀,hr₀,B*r₀,δ⟩
      let ζ := roughThreshold strength L k₀
      let ζRG := roughThreshold strength L (k₀+1)
      let d := physicalContinuationData P L m hm hr₀ hα hClamp.le strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
        Aband tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump counterterm
      let r (v : ℝ) := Real.exp v*r₀
      let hr (v : ℝ) := mul_pos (Real.exp_pos v) hr₀
      let ht₀ (v : ℝ) := mul_pos hα (cutoffTime_pos hr₀ v)
      let init := clampedScreeningInitial hClamp.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U (j : ℕ) := physicalScreeningValidOnProduct hm init (Q j)
      let raw (j : ℕ) := physicalScreeningOnProduct m hm init (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U j).operator
      let b (i : ℕ) (v : ℝ) := physicalArityFullMass (μ i) (mul_pos hα (sq_pos_of_pos (hr v)))
        (ordinaryEffectivePath hm r₀ (raw i).operator v) 2
      let y (j : ℕ) (v : ℝ) := ordinaryCumulantNorm 1 (r v) (removeCumulantDiagonal (α*cutoffTime r₀ v)
        (physicalRelativeCumulant (μ j) (ht₀ v) (fun _ : Fin 1 ↦ V j v) physicalMeanEndpointOrder))
      zMin ≤ ζ → ζRG ≤ zMax → weakLower ≤ K*ζ →
      tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < n, rate ≤ rareRate j) →
      d.StrictRough (d.tailBefore 0 0) →
      ∀ i ≤ n, ∀ u ∈ Icc (0:ℝ) 1,
      (∀ j ≤ i, d.History j → d.Rough (d.tailBefore j 0) →
        ∀ w ∈ Icc (0:ℝ) 1, d.weakBefore j w) →
      d.History i → d.MeanPrefix i u →
      let T := s i+(s (i+1)-s i)*u
      ∀ j ≤ i, ∀ v ∈ Icc (t j) (if j=i then T else t (j+1)),
        (∀ ω, physicalScreeningGapAt m hm (hr v) δ ((U j).operator ω)) ∧
        |physicalNormalizedMean P L m hm r₀ hClamp.le strength ε (φ.sample W ε) (φ.measurable_sample W ε)
          (Q j) (unitTorusConstantDomain : UnitTorusL2) (counterterm,v)| ≤ Aband*g^2 ∧
        y j v ≤ D*(1+Real.log L)^j₀*g^2 ∧ ‖(L:ℂ)*b j v‖ ≤ Bmass*strength^2 ∧
        ‖b j v-(covarianceClockReference strength L v : ℂ)‖ ≤
          E₀*covarianceClockErrorRate strength (2*j₀) L R * Real.exp ((2*rgCoefficient*(Bmass*g^2))*v) := by
  obtain ⟨B₀,hB₀,hOrd⟩ := exists_eventually_physicalTerminalOrdinaryContinuation_control_weak_cutoff hm hδ hδsmall
  obtain ⟨G₀,hG₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  refine ⟨max B₀ G₀,hB₀.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass K k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  have hBLo : B₀ ≤ B := (le_max_left _ _).trans hBwidth
  have hGLo : G₀ ≤ B := (le_max_right _ _).trans hBwidth
  have hB : 0 ≤ B := ((by norm_num : (0:ℝ) ≤ 16).trans hB₀).trans hBLo
  obtain ⟨_,_,hOrd⟩ := hOrd hBLo φ W (K := K) hc ha hα hα' hClamp hStep hSize
    hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  intro Aclip Aband hAclip hAband
  obtain ⟨p,E,Y,Z,Γ,hE,hY,hZ,hΓ,hOrd⟩ := hOrd hAclip hAband
  refine ⟨p,Y*Γ,E,mul_nonneg hY (zero_le_one.trans hΓ),hE,?_⟩
  have hSmall : Tendsto (fun ε ↦ Aclip*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul Aclip
  filter_upwards [hOrd,hGap hGLo φ W hc ha hα hClamp.le hStep hSize strength,
    eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep,
    hSmall.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ),
    eventually_physicalOrdinary_rgThreshold_covers hStrength.le one_pos K k₀]
    with ε hOrd hGap hGeometry hSmall hL hCover
  intro r₀ L g R S hε counterterm hTerm tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump hr₀ n q s t Q ζ ζRG d r hr ht₀ init μ U raw V b y
    hz hMax hzWeak hTail hWeakRate hRareRate hInitial i hi u hu hWeak hHistory hMean T j hj v hv
  obtain ⟨_,_,_,_,_,_,_,ht,h₀,hn,hn',_,hCount,hPrefix,hRadius,hRatio,hGeom⟩ := hGeometry hε
  have hnS : (n:ℝ)*Real.log a ≤ S := hn
  have hnS' : S ≤ ((n+1:ℕ):ℝ)*Real.log a := hn'.le
  have hCut (i : Fin n) : cutoffTime r₀ (s (i.val+1)) = (q i).radius^2 := by
    have hClock : s (i.val+1) = t (i.val+1) := physicalTerminalShootingClock_eq_at_prefix ha.le hnS i.isLt
    have hQ : Q (i.val+1) (Fin.last i.val) = q i := by
      change physicalScreeningPrefixes q _ (i.val+1) (Fin.last i.val) = _
      rw [physicalScreeningPrefixes_of_le q _ i.isLt]
      exact congrArg q (Fin.ext rfl)
    rw [hClock,cutoffTime_eq_clockRadius_sq]
    change (r (t (i.val+1)))^2 = (q i).radius^2
    have hR' : (Q (i.val+1) (Fin.last i.val)).radius = r (t (i.val+1)) := hRadius i i.isLt
    exact congrArg (·^2) (hR'.symm.trans (congrArg ScreeningRadius.radius hQ))
  have hNext := physicalContinuationData_nextTail P L m hm hr₀ hα hClamp.le strength ε
    (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2) hCut
    Aband tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump counterterm
  have hTruncJ : (if j=i then T else t (j+1)) ≤ (if j=n then S else t (j+1)) :=
    (physicalTerminalShootingClock_truncate ha hi hnS hnS' hu).2.2.2.2 j hj
  have hEarlier : v ≤ T := by
    by_cases h : j=i
    · simpa only [if_pos h] using hv.2
    · exact (show v ≤ t (j+1) from hv.2.trans_eq (if_neg h)).trans
        ((ht.monotone (by omega : j+1 ≤ i)).trans
          (physicalTerminalShootingClock_truncate ha hi hnS hnS' hu).1.1)
  have hEnd : v ≤ t (j+1) := hv.2.trans
    (hTruncJ.trans (by
      by_cases h : j=n
      · rw [if_pos h,h]
        exact hnS'
      · exact (if_neg h).le))
  obtain ⟨w,hw,hvEq,hwu⟩ := physicalTerminalShootingClock_parameter_of_earlier_window ha hi hj hnS hnS' hu
    hv.1 hEnd hEarlier
  have hHistJ : d.History j := fun k hk ↦ hHistory k (hk.trans_le hj)
  have hMeanJ : d.MeanPrefix j w := by
    by_cases h : j=i
    · subst j
      exact ContinuationData.meanPrefix_mono hMean (hwu rfl)
    · exact ContinuationData.meanPrefix_mono (ContinuationData.meanPrefix_earlier hMean (lt_of_le_of_ne hj h)) hw.2
  have hWeakJ : ∀ p ∈ Icc (0:ℝ) w, d.weakBefore j p := fun p hp ↦
    hWeak j hj hHistJ (d.rough_entry_of_history hInitial hNext hHistJ) p ⟨hp.1,hp.2.trans hw.2⟩
  have hWeakI : ∀ p ∈ Icc (0:ℝ) u, d.weakBefore i p := fun p hp ↦
    hWeak i le_rfl hHistory (d.rough_entry_of_history hInitial hNext hHistory) p ⟨hp.1,hp.2.trans hu.2⟩
  have hFlow := (physicalContinuationData_geometric_prefix_bounds P φ W (zero_le_one.trans hL) hm hr₀ hα hClamp.le
    ha strength counterterm q ⟨r₀,hr₀,B*r₀,δ⟩ hnS hnS' Aband tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump hi hu ⟨hz.trans hCover.1,hMax⟩
    (hzWeak.trans hCover.2.1) hTail hWeakRate
    (fun j hj ↦ hRareRate j (hj.trans_le hi)) hHistory hMean hWeakI).1
  obtain ⟨hBv,hEv,_,_,_,hYv,_⟩ := hOrd hε counterterm hTerm tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump hz hMax hzWeak hTail hWeakRate hRareRate j (hj.trans hi) w hw hHistJ hMeanJ hWeakJ
  rw [← hvEq] at hBv hEv hYv
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hRatio' : (r v)^2 ≤ (1+δ/2)*(r (t j))^2 :=
    (pow_le_pow_left₀ (hr _).le (hMon (hv.2.trans hTruncJ)) _).trans
      (hRatio j (hj.trans hi))
  have hEntry := (hGap hε counterterm (hTerm.trans hSmall)).1 j (hj.trans hi)
  have hGapJ (p : Ω × (Fin j → UnitTorusCandidate)) :=
    physicalScreeningGapAt_between hm (hr (t j)) (hr v) hδ (hMon hv.1) hRatio' _ (hEntry p)
  have hMargin : 0 ≤ ((Bmass-(discriminant strength)⁻¹)/3)*g^2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hBmass.le) (by norm_num)) (sq_nonneg _)
  have hvB : ‖b j v‖ ≤ Bmass*g^2 := hBv.le.trans (sub_le_self _ hMargin)
  have hg : L*g^2 = strength^2 := by
    change logCutoff ε*(strength/Real.sqrt (logCutoff ε))^2 = strength^2
    rw [div_pow,Real.sq_sqrt (zero_le_one.trans hL)]
    field_simp [ne_of_gt (zero_lt_one.trans_le hL)]
    <;> ring
  have hCov : ‖(L:ℂ)*b j v‖ ≤ Bmass*strength^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hL)]
    exact (mul_le_mul_of_nonneg_left hvB (zero_le_one.trans hL)).trans_eq (by rw [mul_left_comm,hg])
  exact ⟨hGapJ,(hFlow j hj v hv).2,hYv.trans_eq (by ring),hCov,hEv⟩

end FixedMass


