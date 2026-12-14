import FixedMass.PhysicalOrdinaryBoundedContinuation
import FixedMass.PhysicalOrdinaryHighZoomWindows
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The bounded-zoom branch reads the original rare failure and stage
activation bounds directly from its reached physical trajectory. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_boundedZoom_no_failure_on_reached_windows
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ Bbudget > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      (hTalenti : TalentiSharpSobolev4)
      (ε z C₀ T zFloor : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
      (hLog : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
      {s a c₀ Bwidth Bclamp strength H Sclip : ℝ}
      (hs : 0 < s) (ha : 1 < a) (hc₀ : 0 < c₀) (hBwidth : 16 ≤ Bwidth)
      (hBclamp : 0 ≤ Bclamp) (hStrength : 0 < strength)
      (hC : ∀ᶠ n in atTop, |C₀ n| * (c₀*ε n)^2 ≤ Sclip*(coupling strength (ε n))^2)
      {κ c z₀ dRare rate A z₁ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 ≤ c)
      (hz₀ : 0 < z₀) (hz₀₁ : z₀ ≤ 1) (hz : Tendsto z atTop (𝓝 z₀))
      (hRare : c*z₀^2 < dRare)
      (hSob : Real.sqrt (2*c*strength^2) ≤ min M ((1-κ)*Real.sqrt sobolevSq))
      (hBudget : Bbudget*Real.sqrt (2*c*strength^2) < 1)
      {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
      {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius),
      let L (n : ℕ) := logCutoff (ε n)
      let r₀ (n : ℕ) := c₀*ε n
      let hr₀ (n : ℕ) := mul_pos hc₀ (hε₀ n)
      let r (n : ℕ) := r₀ n*Real.exp (T n)
      let U₀ (n : ℕ) := clampedScreeningInitial hBclamp strength (ε n) (C₀ n)
        (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
      Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s) →
      (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a Bwidth H (ε n*φ.radius)
        rate dRare A (zFloor n) z₁ (T n) (U₀ n) (q n)) →
      (∀ᶠ n in atTop, z n ≤ 1) →
      (∀ᶠ n in atTop, Real.exp (-(c*L n*(z n)^2)) ≤
        physicalOrdinaryRoughTail P (L n) m hm (hr₀ n) hα (U₀ n) (q n) (T n) (z n)) →
      False := by
  obtain ⟨B,hB,hMain⟩ := exists_physicalOrdinary_boundedZoom_no_failure hm hδ hα hM
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ φ WN hTalenti ε z C₀ T zFloor hε₀ hε₁ hLog s a c₀ Bwidth Bclamp strength H Sclip
    hs ha hc₀ hBwidth hBclamp hStrength hC κ c z₀ dRare rate A z₁ hκ hκ₁ hc hz₀ hz₀₁ hz hRare hSob
    hBudget k₀ hk₀ N q L r₀ hr₀ r U₀ hScale hReached hZ₁ hFail
  have hr (n : ℕ) : 0 < r n := mul_pos (hr₀ n) (Real.exp_pos (T n))
  have hr₁ (n : ℕ) : r n ≤ 1 := (hReached n).radius_le_half.trans (by norm_num)
  have hC' := tendsto_physicalOrdinary_boundedZoom_counterterm ε r C₀ hε₀ hε₁ hr hLog hc₀ hs hScale hC
  have hClock (n : ℕ) : r₀ n*a^(N n) ≤ r n := by
    rw [← Real.exp_log (zero_lt_one.trans ha),← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hReached n).clock_lower) (hr₀ n).le
  have hLower := (tendsto_roughThreshold_atTop_zero strength k₀).comp hLog
  have hSc : ∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (L n) k₀ ≤ z n ∧ z n ≤ 1 := by
    filter_upwards [hZ₁,hz.eventually (Ioi_mem_nhds hz₀),hLower.eventually_lt hz hz₀] with n hn hn₀ hζ
    have h := hReached n
    have hSmall : 2*Real.sqrt (2*α) ≤ 2*Real.sqrt (4*α) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hα])) (by norm_num)
    exact ⟨hr₁ n,h.radius_periodic,h.heat_time_small,hSmall.trans h.heat_periodic,hn₀,hζ.le,hn⟩
  let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
  let U (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (le_rfl : N n ≤ N n)
  have hCast (n : ℕ) : (Fin.castLE (le_rfl : N n ≤ N n) : Fin (N n) → Fin (N n)) = id := by
    funext j
    exact Fin.ext rfl
  have hGap (n : ℕ) : ∀ᵐ p ∂(μ n), physicalScreeningGapAt m hm (hr n) δ ((U n).operator p) := by
    have hh := (hReached n).gap (N n) le_rfl (T n) ⟨(hReached n).clock_lower,(if_pos rfl).ge⟩
    rw [hCast,comp_id] at hh
    have h := ae_physicalScreeningOnProduct_gap_of_valid (P := P) hm (hr n) (L n) (U₀ n) (q n) hh
    filter_upwards [h] with p hp
    dsimp only [U]
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningPrefixOperator_all]
    exact hp
  have hStage (n : ℕ) (i : Fin (N n)) :=
    physicalOrdinaryReachedWindow_rare_step_readout hm (hr₀ n) hα ha (U₀ n) (q n) i (hReached n)
  have hStage₀ (n : ℕ) (i : Fin (N n)) : r₀ n ≤ (q n i).radius := by
    rw [(hReached n).stage_geometry i |>.1]
    exact le_mul_of_one_le_right (hr₀ n).le (one_le_pow₀ ha.le)
  have hFail' : ∀ᶠ n in atTop, Real.exp (-(c*L n*(z n)^2)) ≤
      (μ n).real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (z n)
        (fun p ↦ effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) ((U n).operator p)) 0)ᶜ := by
    filter_upwards [hFail] with n hn
    have h := measureReal_physicalRoughKernelBad_onSchedulePrefix_eq_origin_at_radius φ WN hm (hr₀ n) hα
      hBclamp (hε₀ n) (hr n) strength (C₀ n) (L n) (q n) (j := N n) le_rfl (T n) (z n) rfl
    change _ = _ at h
    rw [hCast,comp_id] at h
    exact hn.trans_eq h.symm
  exact hMain P φ WN hTalenti ε r z C₀ hε₀ hε₁ hr hr₁ hLog hs ha hc₀ hBwidth hBclamp hStrength hScale hC'
    hκ hκ₁ hc hz₀ hz₀₁ hz hRare hSob hBudget hk₀ q N (fun _ ↦ le_rfl) hClock hSc hGap
    (.of_forall fun n i _ ↦ ⟨(hStage n i).1,hStage₀ n i,(hStage n i).2⟩) hFail'

end FixedMass

