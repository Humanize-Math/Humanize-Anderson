import FixedMass.PhysicalContinuationGeometricPrefixBounds
import FixedMass.PhysicalOrdinaryPrefixControl
import FixedMass.PhysicalTerminalScheduleGap
import FixedMass.PhysicalTerminalScheduleReach

/-! Continuation supplies precisely the preceding rough and rare tails
and mean band needed for the ordinary arity hierarchy. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryContinuationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6300000 in
theorem exists_eventually_physicalTerminalOrdinaryContinuation_control
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate tailRate strength Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∃ Zinit : ℝ, 0 ≤ Zinit ∧
      ∀ {Aclip Aband : ℝ}, 0 ≤ Aclip → 0 ≤ Aband →
      ∃ (p : ℕ) (E₀ Y₀ Z₀ Γ₀ : ℝ), 0 ≤ E₀ ∧ 0 ≤ Y₀ ∧ 0 ≤ Z₀ ∧ 1 ≤ Γ₀ ∧
      ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g := coupling strength ε
      let Γ := Γ₀*(1+Real.log L)^p
      let R := terminalPhysicalRadius ε
      let M := Bmass*g^2
      let dMargin := ((Bmass-(discriminant strength)⁻¹)/3)*g^2
      let E := E₀*covarianceClockErrorRate strength (2*p) L R
      let S := terminalPhysicalClock c ε
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * r₀^2 ≤ Aclip*g^2 →
      ∀ (tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let hr₀ := mul_pos hc hε
      let n := screeningCount r₀ a R
      let q := geometricScreeningSteps (rFinal := R) hr₀ ha B δ
      let s := physicalTerminalShootingClock a S
      let Q := physicalScreeningPrefixes q ⟨r₀,hr₀,B*r₀,δ⟩
      let ζ := roughThreshold strength L k₀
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
      let z (j : ℕ) (v : ℝ) := ordinaryCumulantNorm 2 (r v) (removeCumulantDiagonal (α*cutoffTime r₀ v)
        (physicalRelativeCumulant (μ j) (ht₀ v) (fun _ : Fin 2 ↦ V j v) coarseCovarianceOrder))
      let arity (j : ℕ) (v : ℝ) := physicalArityProfile (μ j) (ht₀ v) (V j v) (r v) 8
      ζ ∈ Icc zMin zMax → weakLower ≤ ζ → tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < n, rate ≤ rareRate j) →
      ∀ i ≤ n, ∀ u ∈ Icc (0:ℝ) 1,
      d.History i → d.MeanPrefix i u → (∀ v ∈ Icc (0:ℝ) u, d.weakBefore i v) →
      let T := s i+(s (i+1)-s i)*u
      ‖b i T‖ < M-dMargin ∧
      ‖b i T-(covarianceClockReference strength L T : ℂ)‖ ≤ E*Real.exp ((2*rgCoefficient*M)*T) ∧
      arity i T 1 ≤ ENNReal.ofReal (Γ*g) ∧
      arity i T 3 ≤ ENNReal.ofReal (Γ*g^4) ∧ arity i T 4 ≤ ENNReal.ofReal (Γ*g^5) ∧
      y i T ≤ Y₀*Γ*g^2 ∧ z i T ≤ Zinit*g^2*Real.exp (-2*T)+Z₀*Γ^2*g^4 := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate tailRate strength Bmass k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  have hB := hB₀.trans hBwidth
  have hB' := (by norm_num : (0:ℝ) ≤ 16).trans hB
  let G := (5/2)*B*(a/(a-1))+φ.radius/c
  have hG : 0 ≤ G := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hB') (div_nonneg (zero_lt_one.trans ha).le (sub_nonneg.mpr ha.le)))
    (div_nonneg φ.radius_nonneg hc.le)
  obtain ⟨Z,hZ,hOrdinary⟩ := φ.exists_eventually_physicalOrdinaryPrefix_control W
    hm hδ hδsmall hα hα' hG hB hc hClamp hSize hRate hTailRate hStrength hCrit hBmass
    (inv_nonneg.mpr (Real.log_pos ha).le) hk₀ e₃ e₄
  refine ⟨Z,hZ,?_⟩
  intro Aclip Aband hAclip hAband
  obtain ⟨p,E,Y,D,K,hE,hY,hD,hK,hOrdinary⟩ := hOrdinary hAclip hAband
  refine ⟨p,E,Y,D,K,hE,hY,hD,hK,?_⟩
  have hSmall : Tendsto (fun ε ↦ Aclip*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul Aclip
  filter_upwards [hOrdinary,hGap hBwidth φ W hc ha hα hClamp.le hStep hSize strength,
    eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB' hStep,
    eventually_physicalTerminalSchedule_prefix_reach φ hc ha hα hδ hB' hStep,
    hSmall.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    tendsto_logCutoff_atTop.eventually_ge_atTop (0:ℝ)]
    with ε hOrd hGap hGeometry hReach hClampBound hL₀
  intro r₀ L g Γ R M dMargin E' S hε counterterm hTerm tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump hr₀ n q s Q ζ d r hr ht₀ init μ U raw V b y z arity
    hz hzWeak hTail hWeakRate hRareRate i hi u hu hHistory hMean hWeak T
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let β (j : ℕ) := if j=i then T else t (j+1)
  have hGeo := hGeometry hε
  obtain ⟨hInitialR,hFinalR,hHalf,hR,hπ,_,hTime,ht,h₀,hn,hn',_,hCount',hPrefix,hRadius,hRatio,hGeom⟩ := hGeo
  have hPost := (hGap hε counterterm (hTerm.trans hClampBound)).1
  have hReach' := (hReach hε).2
  obtain ⟨hT,hTS,_,_,hEnd⟩ := physicalTerminalShootingClock_truncate ha hi hn hn'.le hu
  obtain ⟨hFlow,hRare⟩ := physicalContinuationData_geometric_prefix_bounds P φ W hL₀ hm hr₀ hα hClamp.le
    ha strength counterterm q ⟨r₀,hr₀,B*r₀,δ⟩ hn hn'.le Aband tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump hi hu hz hzWeak hTail hWeakRate (fun j hj ↦ hRareRate j (hj.trans_le hi))
    hHistory hMean hWeak
  have hCount : (i:ℝ) ≤ (Real.log a)⁻¹*L :=
    ((Nat.cast_le.mpr hi).trans hCount').trans_eq (by rw [div_eq_mul_inv,mul_comm])
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hrT : r T ≤ R := (hrM hTS).trans_eq hFinalR
  have hRatio' (j : ℕ) (hj : j ≤ i) : (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2 :=
    (pow_le_pow_left₀ (hr _).le (hrM (hEnd j hj)) _).trans (hRatio j (hj.trans hi))
  have h := hOrd hε counterterm hTerm i Q t ht h₀ hT.1 hTS hCount
    ((pow_le_pow_left₀ (hr T).le (hrM hTS) 2).trans hHalf) (hrT.trans hR)
    ((mul_le_mul_of_nonneg_left hrT (by positivity)).trans hπ)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr T).le hrT 2) hα.le)
      (by norm_num)).trans hTime)
    (fun j hj ↦ hPrefix j (hj.trans_le hi)) (fun j hj ↦ hRadius j (hj.trans_le hi)) hRatio'
    (fun j hj ↦ hPost j (hj.trans hi)) (fun j hj ↦ hReach' j (hj.trans hi))
    (fun j hj ↦ hGeom j (hj.trans_le hi)) hRare
    (fun j hj v hv ↦ (hFlow j hj v hv).1) (fun j hj v hv ↦ (hFlow j hj v hv).2)
    i le_rfl T ⟨hT.1,(if_pos rfl).ge⟩
  exact h

end FixedMass
