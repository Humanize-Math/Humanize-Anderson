import FixedMass.PhysicalCandidateStageBound
import FixedMass.ScreeningPrefixLaw

/-! Weighted rare-candidate tails across the actual finite schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalStagePrefix {n : ℕ} (q : Fin n → ScreeningRadius) (i : Fin n) :
    Fin (i.1 + 1) → ScreeningRadius := q ∘ Fin.castLE i.isLt

def physicalScheduleRareCandidateCount {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) : ℝ :=
  ∑ i, ((q i).radius / r) ^ 2 *
    physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) E (screeningPrefixView i.isLt p)

set_option maxHeartbeats 1300000 in
theorem measureReal_physicalScheduleRareCandidateCount_le_of_stage_tails
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (L r t u : ℝ) {E : Set UnitTorus} (hE : MeasurableSet E)
    (hStage : ∀ i : Fin n,
      (physicalScreeningProductLaw P L (physicalStagePrefix q i)).real {p | t < ((q i).radius / r) ^ 2 *
        physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) E p} ≤ u) :
    (physicalScreeningProductLaw P L q).real {p | (n : ℝ) * t < physicalScheduleRareCandidateCount m hm U q r E p} ≤
      (n : ℝ) * u := by
  let X := Ω × (Fin n → UnitTorusCandidate)
  let μ := physicalScreeningProductLaw P L q
  let operator (i : Fin n) (p : Ω × (Fin (i.1+1) → UnitTorusCandidate)) := ((q i).radius / r)^2 *
    physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) E p
  let Z (i : Fin n) (p : X) := operator i (screeningPrefixView i.isLt p)
  let A (i : Fin n) := {p : X | t < Z i p}
  have hA (i : Fin n) : μ.real (A i) ≤ u := by
    let F := {p : Ω × (Fin (i.1+1) → UnitTorusCandidate) | t < operator i p}
    have hF : MeasurableSet F := measurableSet_lt measurable_const (measurable_const.mul
      (measurable_physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) hE))
    have hMP := measurePreserving_screeningPrefixView P L i.isLt q
    change μ.real (screeningPrefixView i.isLt ⁻¹' F) ≤ u
    rw [Measure.real,hMP.measure_preimage hF.nullMeasurableSet]
    exact hStage i
  have hSub : {p : X | (n : ℝ) * t < physicalScheduleRareCandidateCount m hm U q r E p} ⊆ ⋃ i, A i := by
    intro p hp
    apply Classical.byContradiction
    intro h
    have hZ (i : Fin n) : Z i p ≤ t := le_of_not_gt (fun hi ↦ h (mem_iUnion.mpr ⟨i,hi⟩))
    have hSum : (∑ i, Z i p) ≤ (n : ℝ) * t := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hZ i)
    exact (not_lt_of_ge hSum) hp
  calc
    _ ≤ μ.real (⋃ i, A i) := measureReal_mono hSub
    _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ _ := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hA i)

set_option maxHeartbeats 1700000 in
theorem eventually_physicalScheduleRareCandidateCount_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {D B c γ A T : ℝ} (hD : 0 ≤ D) (hB : 0 < B) (hc : 0 < c) (hγ : 0 < γ)
    (hA : 1 ≤ A) (hT : 0 ≤ T) (k : ℕ) (strength : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in cutoffFilter, 0 < ε → ∀ (counterterm r : ℝ) (n : ℕ)
      (q : Fin n → ScreeningRadius) (I : Fin n → ℝ),
      let L := logCutoff ε
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      (n : ℝ) ≤ T * L → r ≤ 1 →
      (∀ i, c * ε ≤ (q i).radius ∧ (q i).radius ≤ r ∧ (q i).width = B * (q i).radius ∧ (q i).width ≤ 8) →
      (∀ i, 2 * ((q i).radius + (q i).inputReach +
        screeningScheduleInputReach (physicalStagePrefix q i ∘ Fin.castSucc) + ε * φ.radius) ≤
          (k : ℝ) * ((q i).radius / 2)) →
      (∀ i, 2 * (1 - scaleFraction ε c (q i).radius) + γ ≤ I i) →
      (∀ i, physicalScreeningProductLaw P L (physicalStagePrefix q i ∘ Fin.castSucc)
        {p | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (physicalStagePrefix q i ∘ Fin.castSucc))
          p 0 < 5 * (q i).delta} ≤ ENNReal.ofReal (Real.exp (-I i * L))) →
      ∀ x : UnitTorus, (physicalScreeningProductLaw P L q).real {p |
        T * (((2*k+1)^4 : ℕ) : ℝ) * L ^ 7 <
          physicalScheduleRareCandidateCount m hm U q r (Metric.closedBall x (A*r)) p} ≤
            C * Real.exp (-(L ^ 2 / 2)) := by
  obtain ⟨C,hC,hStage⟩ := eventually_physicalLastRareCandidateCount_le φ W m hm hD hB hc hγ hA k strength
  refine ⟨T*C,mul_nonneg hT hC,?_⟩
  filter_upwards [hStage,tendsto_logCutoff_atTop.eventually_ge_atTop 1] with ε hStageε hL
  intro hε counterterm r n q I L U hn hr hScales hReach hI hRare x
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let d : ℝ := ((2*k+1)^4 : ℕ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hPrefix (i : Fin n) : physicalStagePrefix q i (Fin.last i.1) = q i := by
    change q (Fin.castLE i.isLt (Fin.last i.1)) = q i
    congr 1
  have hTail (i : Fin n) := hStageε hε counterterm r (I i) i.1 (physicalStagePrefix q i)
  have hStageBound (i : Fin n) :
      (physicalScreeningProductLaw P L (physicalStagePrefix q i)).real {p | d * L^6 < ((q i).radius/r)^2 *
        physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) (Metric.closedBall x (A*r)) p} ≤
          C * Real.exp (-(L^2)) := by
    have h := hTail i
    dsimp only at h
    rw [hPrefix i] at h
    exact h (hScales i).1 (hScales i).2.1 hr (hScales i).2.2.1 (hScales i).2.2.2 (hReach i) (hI i) (hRare i) x
  have hBoth := measureReal_physicalScheduleRareCandidateCount_le_of_stage_tails P m hm U q L r
    (d * L^6) (C * Real.exp (-(L^2))) Metric.isClosed_closedBall.measurableSet hStageBound
  have hLevel : (n : ℝ) * (d * L^6) ≤ T * d * L^7 :=
    (mul_le_mul_of_nonneg_right hn (mul_nonneg hd (pow_nonneg hL₀ _))).trans_eq (by ring)
  have hDep : (n : ℝ) * (C * Real.exp (-(L^2))) ≤ (T*C) * Real.exp (-(L^2/2)) := by
    have hExp : L ≤ Real.exp (L^2/2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith only [sq_nonneg (L-1)]
    calc
      _ ≤ (T * L) * (C * Real.exp (-(L^2))) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = T*C * (L * Real.exp (-(L^2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)) (mul_nonneg hT hC)
  exact (measureReal_mono (fun _ hp ↦ hLevel.trans_lt hp)).trans (hBoth.trans hDep)

theorem geometricScreeningSteps_prefixInputReach_le {r₀ a r : ℝ} (hr : 0 < r₀)
    (ha : 1 < a) {B : ℝ} (hB : 0 ≤ B) (δ : ℝ) (i : Fin (screeningCount r₀ a r)) :
    let q := geometricScreeningSteps hr ha (rFinal := r) B δ
    screeningScheduleInputReach (physicalStagePrefix q i ∘ Fin.castSucc) ≤
      (5 / 2) * B * (a / (a - 1)) * (q i).radius := by
  intro q
  let b := screeningRadius r₀ a (i.1 + 1)
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hb : 0 < b := screeningRadius_pos hr ha₀ _
  have hi : screeningRadius r₀ a i.1 ≤ b := by
    change r₀ * a ^ i.1 ≤ r₀ * a ^ (i.1+1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (Nat.le_succ _)) hr.le
  have hSum := sum_screeningRadius_succ_mul (r₀ := r₀) (a := a) i.1
  have hBound : (∑ j ∈ Finset.range i.1, screeningRadius r₀ a (j + 1)) ≤
      (a / (a - 1)) * b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr ha)]
    linarith only [hSum,mul_le_mul_of_nonneg_left hi ha₀.le,mul_nonneg ha₀.le hr.le]
  have hFactor : screeningScheduleInputReach (physicalStagePrefix q i ∘ Fin.castSucc) =
      ((5 / 2) * B) * ∑ j ∈ Finset.range i.1, screeningRadius r₀ a (j+1) := by
    calc
      _ = ∑ j : Fin i.1, ((5 / 2) * B) * screeningRadius r₀ a (j.1+1) := by
        unfold screeningScheduleInputReach
        apply Finset.sum_congr rfl
        intro j _
        change (5 / 2) * max 0 (B * screeningRadius r₀ a (j.1+1)) = _
        rw [max_eq_right (mul_nonneg hB (screeningRadius_pos hr ha₀ _).le)]
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (((5/2)*B) * ·) (Fin.sum_univ_eq_sum_range (fun j ↦ screeningRadius r₀ a (j+1)) i.1)
  rw [hFactor]
  have h := mul_le_mul_of_nonneg_left hBound (show 0 ≤ (5 / 2) * B by positivity)
  exact h.trans_eq (by change _ = (5/2) * B * (a/(a-1)) * b; ring)

set_option maxHeartbeats 1300000 in
theorem eventually_geometricRareCandidateCount_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {D B c a A strength ν γ δ : ℝ} (hD : 0 ≤ D) (hB : 0 < B) (hc : 0 < c)
    (ha : 1 < a) (hγ : 0 < γ) (hA : 1 ≤ A)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ᶠ ε in cutoffFilter,
      ∀ (hε : 0 < ε) (counterterm r : ℝ), c * ε ≤ r → r ≤ 1 → B * r ≤ 8 →
      let L := logCutoff ε
      let q := geometricScreeningSteps (mul_pos hc hε) ha (rFinal := r) B δ
      let U := clampedScreeningInitial hD strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      (∀ i, physicalScreeningProductLaw P L (physicalStagePrefix q i ∘ Fin.castSucc)
        {p | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (physicalStagePrefix q i ∘ Fin.castSucc))
          p 0 < 5 * (q i).delta} ≤
        ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q i).radius)) * L))) →
      ∀ x : UnitTorus, (physicalScreeningProductLaw P L q).real {p |
        C₁ * L ^ 7 < physicalScheduleRareCandidateCount m hm U q r (Metric.closedBall x (A*r)) p} ≤
          C₂ * Real.exp (-(L ^ 2 / 2)) := by
  let T := 2 / Real.log a
  have hT : 0 ≤ T := div_nonneg (by norm_num) (Real.log_pos ha).le
  let U₀ := (5/2) * B * (a / (a-1))
  let d := 4 * (1 + (5/2)*B + U₀ + φ.radius/c)
  let k := ⌈d⌉₊
  obtain ⟨C,hC,h⟩ := eventually_physicalScheduleRareCandidateCount_le φ W m hm hD hB hc hγ hA hT k strength
  refine ⟨T * (((2*k+1)^4 : ℕ) : ℝ),C,by positivity,hC,?_⟩
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  filter_upwards [h,hεOne,tendsto_logCutoff_atTop.eventually_ge_atTop |Real.log c|] with ε hAll hε₁ hLog
  intro hε counterterm r hr₀ hr hBlarge L q U hRare x
  let N := screeningCount (c*ε) a r
  have hrInit : 0 < c*ε := mul_pos hc hε
  have hLogTime : Real.log (r / (c*ε)) ≤ 2*L := by
    have hrPos : 0 < r := hrInit.trans_le hr₀
    have hLogR := Real.log_nonpos hrPos.le hr
    have hL : L = -Real.log ε := by dsimp only [L,logCutoff]; rw [one_div,Real.log_inv]
    rw [Real.log_div hrPos.ne' hrInit.ne',Real.log_mul hc.ne' hε.ne']
    change |Real.log c| ≤ L at hLog
    linarith only [hLogR,neg_abs_le (Real.log c),hLog,hL]
  have hN : (N : ℝ) ≤ T*L := (screeningCount_le_logCost hrInit ha hr₀ hLogTime).trans_eq (by dsimp only [T]; ring)
  have hScale (i : Fin N) : c*ε ≤ (q i).radius ∧ (q i).radius ≤ r ∧
      (q i).width = B * (q i).radius ∧ (q i).width ≤ 8 := by
    have hLo : c*ε ≤ (q i).radius := le_mul_of_one_le_right hrInit.le (one_le_pow₀ ha.le)
    have hHi : (q i).radius ≤ r :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le i.isLt) hrInit.le).trans (screeningCount_brackets hrInit ha hr₀).1
    exact ⟨hLo,hHi,rfl,(mul_le_mul_of_nonneg_left hHi hB.le).trans hBlarge⟩
  have hReach (i : Fin N) : 2 * ((q i).radius + (q i).inputReach +
      screeningScheduleInputReach (physicalStagePrefix q i ∘ Fin.castSucc) + ε * φ.radius) ≤
        (k : ℝ) * ((q i).radius / 2) := by
    let b := (q i).radius
    have hb : 0 < b := (q i).radius_pos
    have hLocal : (q i).inputReach = (5/2)*B*b := by
      change (5/2)*max 0 (B*b) = _
      rw [max_eq_right (mul_nonneg hB.le hb.le),mul_assoc]
    have hPre : screeningScheduleInputReach (physicalStagePrefix q i ∘ Fin.castSucc) ≤ U₀ * b :=
      geometricScreeningSteps_prefixInputReach_le hrInit ha hB.le δ i
    have hNoise : ε * φ.radius ≤ (φ.radius/c)*b := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      nlinarith only [mul_le_mul_of_nonneg_left (hScale i).1 φ.radius_nonneg]
    have hGrid : d * (b/2) ≤ (k : ℝ) * (b/2) := mul_le_mul_of_nonneg_right (Nat.le_ceil d) (half_pos hb).le
    rw [hLocal]
    change 2 * (b + (5/2)*B*b + screeningScheduleInputReach (physicalStagePrefix q i ∘ Fin.castSucc) +
      ε * φ.radius) ≤ (k : ℝ) * (b/2)
    calc
      _ ≤ 2 * (b + (5/2)*B*b + U₀*b + (φ.radius/c)*b) := by gcongr
      _ = d * (b/2) := by dsimp only [d]; ring
      _ ≤ _ := hGrid
  exact hAll hε counterterm r N q (fun i ↦ ldBudget strength ν (scaleFraction ε c (q i).radius))
    hN hr hScale hReach (fun i ↦ hBudget _ (scaleFraction_mem hε hε₁ hc (hScale i).1)) hRare x

end FixedMass
