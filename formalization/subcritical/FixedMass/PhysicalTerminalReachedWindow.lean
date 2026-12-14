import FixedMass.PhysicalOrdinaryReachedWindow
import FixedMass.PhysicalContinuationGeometricPrefixBounds
import FixedMass.PhysicalTerminalScheduleReach
import FixedMass.PhysicalTerminalScheduleGap

/-! A reached continuation prefix supplies the actual ordinary window,
including the rare candidate rate and the geometric input reach. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalTerminalReachedWindow
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hClamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (strength : ℝ),
      let H := (5/2)*B*(a/(a-1))+φ.radius/c
      0 ≤ H ∧ ∀ᶠ ε in cutoffFilter,
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * (c*ε)^2 ≤ 1/8 →
      ∀ (meanConstant tailConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℝ → Prop),
      let L := logCutoff ε
      let r₀ := c*ε
      let hr₀ := mul_pos hc hε
      let n := screeningCount r₀ a (terminalPhysicalRadius ε)
      let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) hr₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let U := clampedScreeningInitial hClamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let data := physicalContinuationData P L m hm hr₀ hα hClamp strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
        meanConstant tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump counterterm
      ∀ (i : ℕ) (hi : i ≤ n) (u : ℝ), u ∈ Icc (0:ℝ) 1 →
      ∀ {tailRate rareFloor z₀ z₁ : ℝ},
      zMin ≤ z₀ → z₀ ≤ z₁ → z₁ ≤ zMax → weakLower ≤ z₀ → tailRate ≤ tailConstant → tailRate ≤ weakRate →
      (∀ j < i, rareFloor ≤ rareRate j) → data.History i → data.MeanPrefix i u →
      (∀ w ∈ Icc (0:ℝ) u, data.weakBefore i w) →
      let T := s i+(s (i+1)-s i)*u
      PhysicalOrdinaryReachedWindow P hm hr₀ hα L δ a B H (ε*φ.radius) tailRate rareFloor 1 z₀ z₁ T
        U (q ∘ Fin.castLE hi) := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp hc ha hα hClamp hStep hSize strength H
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 16).trans (hB₀.trans hBwidth)
  have hH : 0 ≤ H := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hB) (div_nonneg (zero_lt_one.trans ha).le (sub_nonneg.mpr ha.le)))
    (div_nonneg φ.radius_nonneg hc.le)
  refine ⟨hH,?_⟩
  have hPer : 0 < 2*Real.sqrt (4*α) := by positivity
  have hPerSmall := tendsto_terminalPhysicalRadius_zero.eventually_le_const (inv_pos.mpr hPer)
  filter_upwards [hGap hBwidth φ W hc ha hα hClamp hStep hSize strength,
    eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep,
    eventually_physicalTerminalSchedule_prefix_reach φ hc ha hα hδ hB hStep,
    tendsto_terminalPhysicalRadius_zero.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    hPerSmall,tendsto_logCutoff_atTop.eventually_ge_atTop (0:ℝ)] with ε hGap hGeometry hReach hHalf hPS hL
  intro hε counterterm hC meanConstant tailConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump L r₀ hr₀ n q s U data i hi u hu tailRate rareFloor z₀ z₁
    hz₀ hz₀₁ hz₁ hzWeak hTail hWeakRate hRare hHistory hMean hWeak T
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let S := terminalPhysicalClock c ε
  let Q := physicalScreeningPrefixes q ⟨r₀,hr₀,B*r₀,δ⟩
  let r (v : ℝ) := r₀*Real.exp v
  let hr (v : ℝ) : 0 < r v := mul_pos hr₀ (Real.exp_pos v)
  let β (j : ℕ) := if j=i then T else t (j+1)
  obtain ⟨_,hRS,_,_,hπ,_,hTime,ht,_,hn,hn',_,_,_,_,hRatio,hGeom⟩ := hGeometry hε
  have hnS : t n ≤ S := hn
  have hnS' : S ≤ t (n+1) := hn'.le
  obtain ⟨hT,hTS,_,_,hβ⟩ := physicalTerminalShootingClock_truncate ha hi hnS hnS' hu
  have hT₁ : T ≤ t (i+1) := hT.2.trans (by
    by_cases h : i=n
    · simpa only [if_pos h,h] using hnS'
    · exact (if_neg h).le)
  have hrMono : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hrTop : r T ≤ terminalPhysicalRadius ε := (hrMono hTS).trans_eq ((mul_comm _ _).trans hRS)
  have hCasts (j : ℕ) (hj : j ≤ i) :
      (q ∘ Fin.castLE hi) ∘ Fin.castLE hj = Q j := by
    change (q ∘ Fin.castLE hi) ∘ Fin.castLE hj = physicalScreeningPrefixes q _ j
    rw [physicalScreeningPrefixes_of_le q _ (hj.trans hi)]
    funext p
    exact congrArg q (Fin.ext rfl)
  have hLast (j : Fin i) : Q (j.val+1) (Fin.last j.val) = q (Fin.castLE hi j) := by
    change physicalScreeningPrefixes q _ (j.val+1) (Fin.last j.val) = q (Fin.castLE hi j)
    rw [physicalScreeningPrefixes_of_le q _ (j.isLt.trans_le hi)]
    exact congrArg q (Fin.ext rfl)
  have hπ' : 2*Real.pi*(r T) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hrTop (by positivity)).trans hπ
  have hTime' : 4*(α*(r T)^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr T).le hrTop 2) hα.le)
      (by norm_num)).trans hTime
  have hPer' : 2*Real.sqrt (4*α) ≤ 1/r T := (le_div_iff₀ (hr T)).mpr (by
    have h := mul_le_mul_of_nonneg_left (hrTop.trans hPS) hPer.le
    rwa [mul_inv_cancel₀ hPer.ne'] at h)
  refine ⟨hT.1,hT₁,hrTop.trans hHalf,hπ',hTime',hPer',?_,?_,?_,?_,?_⟩
  · intro j
    have hj : j.val < n := j.isLt.trans_le hi
    have h := hGeom j.val hj
    change 2*Real.pi*(Q (j.val+1) (Fin.last j.val)).radius ≤ 1 ∧
      4*(α*(Q (j.val+1) (Fin.last j.val)).radius^2) ≤ 1 ∧
      (Q (j.val+1) (Fin.last j.val)).width = B*(Q (j.val+1) (Fin.last j.val)).radius ∧
      (Q (j.val+1) (Fin.last j.val)).width ≤ 8 ∧ 0 < (Q (j.val+1) (Fin.last j.val)).delta ∧ _ at h
    rw [hLast j] at h
    exact ⟨rfl,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  · intro j hj
    rw [hCasts j hj]
    have h := (hReach hε).2 j (hj.trans hi)
    change screeningScheduleInputReach (Q j)+ε*φ.radius ≤ H*(Real.exp (t j)*r₀) at h
    exact h.trans_eq (congrArg (H*·) (mul_comm _ _))
  · intro j hj v hv ω
    rw [hCasts j hj]
    have hEntry := (hGap hε counterterm hC).1 j (hj.trans hi) ω
    have hRatio' : (r v)^2 ≤ (1+δ/2)*(r (t j))^2 := by
      have h := (pow_le_pow_left₀ (hr v).le (hrMono (hv.2.trans (hβ j hj))) 2)
      exact h.trans (by simpa only [r,mul_comm r₀] using hRatio j (hj.trans hi))
    exact physicalScreeningGapAt_between hm (hr (t j)) (hr v) hδ (hrMono hv.1) hRatio' _
      ((physicalScreeningGapAt_congr_radius hm (mul_comm _ _) _).mp hEntry)
  · intro j hj v w hv hw
    rw [hCasts j hj,one_mul]
    have h := (physicalContinuationData_geometric_prefix_bounds P φ W hL hm hr₀ hα hClamp ha strength counterterm
      q ⟨r₀,hr₀,B*r₀,δ⟩ hnS hnS' meanConstant tailConstant zMin zMax weakLower weakRate rareRate
      momentBefore momentJump hi hu ⟨hz₀.trans hw.1,hw.2.trans hz₁⟩ (hzWeak.trans hw.1)
      hTail hWeakRate hRare hHistory hMean hWeak).1 j hj v hv
    exact h.1
  · intro j q₀
    change physicalScreeningProductLaw P L ((q ∘ Fin.castLE hi) ∘ Fin.castLE j.isLt.le)
      {p | screeningEnergy m hm (q (Fin.castLE hi j))
          (physicalScreeningOnProduct m hm U ((q ∘ Fin.castLE hi) ∘ Fin.castLE j.isLt.le)) p 0 <
        5*(q (Fin.castLE hi j)).delta} ≤ _
    rw [hCasts j.val j.isLt.le,← hLast j]
    exact (physicalContinuationData_geometric_prefix_bounds P φ W hL hm hr₀ hα hClamp ha strength counterterm
      q ⟨r₀,hr₀,B*r₀,δ⟩ hnS hnS' meanConstant tailConstant zMin zMax weakLower weakRate rareRate
      momentBefore momentJump hi hu ⟨hz₀,hz₀₁.trans hz₁⟩ hzWeak hTail hWeakRate hRare hHistory hMean hWeak).2 j.val j.isLt

end FixedMass
