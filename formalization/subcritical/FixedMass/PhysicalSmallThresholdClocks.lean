import FixedMass.PhysicalNonlinearClockWindow
import FixedMass.PhysicalPointEarlierContinuation
import FixedMass.ScreeningClockIndex

/-! The two cutoffs in the small-threshold argument select the actual
latest physical prefix, including the post-jump side at equality. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem physicalSmallThresholdClocks_bounds {a L r₀ T : ℝ} (ha : 1 < a) (hL : 2 ≤ L)
    (hr₀ : 0 < r₀) {N : ℕ}
    (hT₀ : (N:ℝ)*Real.log a ≤ T) (hT₁ : T ≤ ((N+1:ℕ):ℝ)*Real.log a) :
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start := max 0 (T-20*Real.log L)
    let mid := max 0 (physicalNonlinearPointSplitTime T)
    let ℓ := screeningClockPrefixIndex t N start
    let j := screeningClockPrefixIndex t N mid
    let R := r₀*Real.exp T
    let r (v : ℝ) := r₀*Real.exp v
    0 ≤ start ∧ start ≤ mid ∧ mid ≤ T ∧ ℓ ≤ j ∧ j ≤ N ∧
    start ∈ Icc (t ℓ) (t (ℓ+1)) ∧ mid ∈ Icc (t j) (t (j+1)) ∧
    L^(-(20:ℝ)) ≤ r start/R ∧
    (0 ≤ T-20*Real.log L → start = T-20*Real.log L ∧ r start = L^(-(20:ℝ))*R) ∧
    (T-20*Real.log L ≤ 0 → start=0 ∧ ℓ=0) ∧
    (physicalNonlinearPointSplitTime T ≤ 0 → mid=0 ∧ j=0 ∧ R ≤ 2*r₀) := by
  intro t start mid ℓ j R r
  have hL₀ : 0 < L := (by norm_num : (0:ℝ) < 2).trans_le hL
  have hd : 0 < Real.log a := Real.log_pos ha
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hd.le).trans hT₀
  have ht0 : t 0 = 0 := by simp only [t,Nat.cast_zero,zero_mul]
  have htm : Monotone t := fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd.le
  have hStart : 0 ≤ start := le_max_left _ _
  have hMid : 0 ≤ mid := le_max_left _ _
  have hSM : start ≤ mid := max_le_max_left 0 (physicalNonlinearPoint_screened_initialClock_le_split hL)
  have hMT : mid ≤ T := max_le hT (physicalNonlinearPointSplitTime_lt T).le
  have hℓj : ℓ ≤ j := monotone_screeningClockPrefixIndex t N hSM
  have hJN : j ≤ N := screeningClockPrefixIndex_le t N mid
  have hR : 0 < R := mul_pos hr₀ (Real.exp_pos _)
  have rMono : Monotone r := fun _ _ h ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hr₀.le
  have hWindow (v : ℝ) (hv : v ∈ Icc (0:ℝ) T) :
      v ∈ Icc (t (screeningClockPrefixIndex t N v)) (t (screeningClockPrefixIndex t N v+1)) := by
    obtain ⟨hl,hu⟩ := screeningClockPrefixIndex_mem_interval (n := N)
      (show v ∈ Icc (t 0) T from ⟨ht0 ▸ hv.1,hv.2⟩)
    refine ⟨hl,hu.trans ?_⟩
    by_cases h : screeningClockPrefixIndex t N v=N
    · rw [if_pos h,h]
      exact hT₁
    · rw [if_neg h]
  have hPow : r (T-20*Real.log L) = L^(-(20:ℝ))*R :=
    physicalNonlinearPoint_screened_initialClock hL₀
  have hLower : L^(-(20:ℝ)) ≤ r start/R := by
    apply (le_div_iff₀ hR).2
    rw [← hPow]
    exact rMono (le_max_right _ _)
  have hAtZero : screeningClockPrefixIndex t N 0 = 0 :=
    screeningClockPrefixIndex_eq_of_mem htm (Nat.zero_le _) ht0.le (Or.inr (by simpa [t] using hd))
  refine ⟨hStart,hSM,hMT,hℓj,hJN,hWindow start ⟨hStart,hSM.trans hMT⟩,hWindow mid ⟨hMid,hMT⟩,hLower,?_,?_,?_⟩
  · intro h
    have hS : start = T-20*Real.log L := max_eq_right h
    exact ⟨hS,(congrArg r hS).trans hPow⟩
  · intro h
    have hS : start = 0 := max_eq_left h
    exact ⟨hS,(congrArg (screeningClockPrefixIndex t N) hS).trans hAtZero⟩
  · intro h
    have hM : mid = 0 := max_eq_left h
    refine ⟨hM,(congrArg (screeningClockPrefixIndex t N) hM).trans hAtZero,?_⟩
    have hR₂ : R = Real.sqrt 2 * r (physicalNonlinearPointSplitTime T) := by
      simpa only [R,r,mul_comm r₀] using physicalNonlinearPointSplit_radius_mul_sqrt_two r₀ T hr₀
    have hSmall : r (physicalNonlinearPointSplitTime T) ≤ r₀ :=
      (rMono h).trans_eq (by simp only [r,Real.exp_zero,mul_one])
    have hSqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 4)).trans_eq (by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)])
    exact hR₂.le.trans (mul_le_mul hSqrt hSmall (mul_nonneg hr₀.le (Real.exp_nonneg _)) (by norm_num))

theorem eventually_roughThreshold_large_deviation_scale {strength : ℝ} (hStrength : 0 < strength)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {z : ℝ}, roughThreshold strength L k₀ ≤ z → 1 ≤ L*z^2 := by
  have hS : 0 < strength^2 := sq_pos_of_pos hStrength
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1/strength^2)] with L hL hLog
  intro z hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hw : 1 ≤ 1+Real.log L := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hζ : 0 ≤ roughThreshold strength L k₀ := by
    unfold roughThreshold
    exact mul_nonneg (mul_nonneg hStrength.le (Real.rpow_nonneg hL₀.le _))
      (pow_nonneg (zero_le_one.trans hw) _)
  have hEq : L*(roughThreshold strength L k₀)^2 = strength^2*(1+Real.log L)^(2*k₀) := by
    rw [roughThreshold,mul_pow,mul_pow,← Real.rpow_mul_natCast hL₀.le,
      show -(1:ℝ)/2*((2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,← pow_mul,Nat.mul_comm k₀ 2]
    generalize (1+Real.log L)^(2*k₀) = q
    field_simp [hL₀.ne']
  have hW : 1/strength^2 ≤ (1+Real.log L)^(2*k₀) :=
    (hLog.trans (le_add_of_nonneg_left zero_le_one)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hw (show 1 ≤ 2*k₀ by omega))
  have hProd := mul_le_mul_of_nonneg_left hW hS.le
  rw [show strength^2*(1/strength^2) = 1 by field_simp [hS.ne'],← hEq] at hProd
  exact hProd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ hz 2) hL₀.le)

end FixedMass
