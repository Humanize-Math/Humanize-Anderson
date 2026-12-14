import FixedMass.PhysicalSmallThresholdClocks
import FixedMass.CoreStripPhysicalRates

/-! The early split stays in the strictly reached history. The late
comparison can use the larger weak-continuation threshold. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Interval Topology

noncomputable section
namespace FixedMass

theorem tendsto_roughThreshold_atTop_zero (strength : ℝ) (k₀ : ℕ) :
    Tendsto (fun L : ℝ ↦ roughThreshold strength L k₀) atTop (𝓝 0) := by
  have h := (tendsto_coarse_logPower_mul_rpow k₀ (a := 1/2) (by norm_num)).const_mul strength
  rw [mul_zero] at h
  refine h.congr' (.of_forall fun L ↦ ?_)
  change strength*((1+Real.log L)^k₀*L^(-(1/2:ℝ))) = strength*L^(-(1:ℝ)/2)*(1+Real.log L)^k₀
  rw [show -(1:ℝ)/2 = -(1/2) by ring]
  ac_rfl

theorem eventually_mul_roughThreshold_le_succ {strength : ℝ} (hStrength : 0 ≤ strength)
    (K : ℝ) (k₀ : ℕ) :
    ∀ᶠ L : ℝ in atTop, K*roughThreshold strength L k₀ ≤ roughThreshold strength L (k₀+1) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (K-1),eventually_ge_atTop (1:ℝ)] with
    L hLog hL
  have hζ : 0 ≤ roughThreshold strength L k₀ := by
    unfold roughThreshold
    exact mul_nonneg (mul_nonneg hStrength (Real.rpow_nonneg (zero_le_one.trans hL) _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hL)) _)
  have hK : K ≤ 1+Real.log L := by linarith only [hLog]
  refine (mul_le_mul_of_nonneg_right hK hζ).trans_eq ?_
  unfold roughThreshold
  rw [pow_succ]
  ac_rfl

theorem physicalSmallThreshold_midpoint_idx_lt
    {a L r₀ T : ℝ} (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) (hL : 2 ≤ L)
    (hr₀ : 0 < r₀) {N : ℕ} (hT₀ : (N:ℝ)*Real.log a ≤ T)
    (hT₁ : T ≤ ((N+1:ℕ):ℝ)*Real.log a) (hSplit : 0 ≤ physicalNonlinearPointSplitTime T) :
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start := max 0 (T-20*Real.log L)
    let mid := max 0 (physicalNonlinearPointSplitTime T)
    screeningClockPrefixIndex t N start < N ∧ screeningClockPrefixIndex t N mid < N := by
  intro t start mid
  obtain ⟨_,_,_,hOrder,_,_,hm,_⟩ := physicalSmallThresholdClocks_bounds ha hL hr₀ hT₀ hT₁
  have hlog : Real.log (4/3) < Real.log 2/2 := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<(4/3)^2) (by norm_num : ((4/3:ℝ)^2)<2)
    rw [Real.log_pow] at h
    linarith only [h]
  have hMid : mid < t N := by
    change (max 0 (physicalNonlinearPointSplitTime T)) < (N:ℝ)*Real.log a
    rw [max_eq_right hSplit,physicalNonlinearPointSplitTime]
    push_cast at hT₁
    nlinarith only [hT₁,ha'.trans_lt hlog]
  have hJ : screeningClockPrefixIndex t N mid < N := by
    by_contra! h
    have hle : t N ≤ t (screeningClockPrefixIndex t N mid) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Real.log_pos ha).le
    exact (not_le_of_gt hMid) (hle.trans hm.1)
  exact ⟨hOrder.trans_lt hJ,hJ⟩

theorem physicalSmallThreshold_microscopic_far_clock
    {a L r₀ T α : ℝ} (ha : 1 < a) (hL : 2 ≤ L) (hr₀ : 0 < r₀) (hα : 0 ≤ α)
    {N : ℕ} (hT₀ : (N:ℝ)*Real.log a ≤ T) (hT₁ : T ≤ ((N+1:ℕ):ℝ)*Real.log a)
    (hSplit : 0 ≤ physicalNonlinearPointSplitTime T) (hStart : T-20*Real.log L ≤ 0) :
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start := max 0 (T-20*Real.log L)
    let mid := max 0 (physicalNonlinearPointSplitTime T)
    let R := r₀*Real.exp T
    start=0 ∧ screeningClockPrefixIndex t N start=0 ∧ mid=physicalNonlinearPointSplitTime T ∧
      L^(-(20:ℝ)) ≤ r₀/R ∧ r₀ ≤ R ∧ α*r₀^2 ≤ α*R^2/2 := by
  intro t start mid R
  let r (v : ℝ) := r₀*Real.exp v
  obtain ⟨_,_,hmT,_,_,_,_,hLow,_,hStart',_⟩ := physicalSmallThresholdClocks_bounds ha hL hr₀ hT₀ hT₁
  obtain ⟨hs,hℓ⟩ := hStart' hStart
  change start=0 at hs
  have hmid : mid = physicalNonlinearPointSplitTime T := max_eq_right hSplit
  have hLow' : L^(-(20:ℝ)) ≤ r₀/R := by
    change L^(-(20:ℝ)) ≤ r start/R at hLow
    simpa only [hs,r,Real.exp_zero,mul_one] using hLow
  have hR₀ : r₀ ≤ r mid := le_mul_of_one_le_right hr₀.le (Real.one_le_exp_iff.mpr (le_max_left _ _))
  have hUpper : r mid ≤ R := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmT) hr₀.le
  have hRatio : R = Real.sqrt 2*(r mid) := by
    rw [hmid]
    simpa only [r,R,mul_comm r₀] using physicalNonlinearPointSplit_radius_mul_sqrt_two r₀ T hr₀
  have hSquare : α*(r mid)^2 = α*R^2/2 := by
    rw [hRatio,mul_pow (Real.sqrt 2) (r mid) 2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  exact ⟨hs,hℓ,hmid,hLow',hR₀.trans hUpper,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hR₀ 2) hα).trans_eq hSquare⟩

theorem measureReal_late_point_tail_of_weak_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    {D E J L K z : ℝ} (hE : 0 ≤ E) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hK : 1 ≤ K) (hz : 0 ≤ z)
    (h : μ.real {p | D*(K*z)^2 < |g p|} ≤ E*(2*Real.exp (-(J*L*(K*z)^2)))) :
    μ.real {p | (D*K^2)*z^2 < |g p|} ≤ E*(2*Real.exp (-(J*L*z^2))) := by
  have hPow : z^2 ≤ (K*z)^2 := pow_le_pow_left₀ hz (le_mul_of_one_le_left hz hK) 2
  have hExp : Real.exp (-(J*L*(K*z)^2)) ≤ Real.exp (-(J*L*z^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hPow (mul_nonneg hJ hL)))
  simpa only [mul_pow,mul_assoc] using h.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num : (0:ℝ)≤2)) hE)

theorem abs_late_mean_of_weak_cutoff {x D K ζ L : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (h : |x| ≤ D*((K*ζ)^2+L⁻¹)) : |x| ≤ (D*K^2)*(ζ^2+L⁻¹) := by
  have hK₂ : (1:ℝ) ≤ K^2 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hK 2
  have hExtra : L⁻¹ ≤ K^2*L⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hL) hK₂
  have hSum : (K*ζ)^2+L⁻¹ ≤ K^2*(ζ^2+L⁻¹) := by
    rw [mul_pow,mul_add]
    exact add_le_add_left hExtra _
  exact h.trans ((mul_le_mul_of_nonneg_left hSum hD).trans_eq (mul_assoc _ _ _).symm)

end FixedMass
