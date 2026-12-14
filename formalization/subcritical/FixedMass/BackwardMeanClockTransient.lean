import FixedMass.BackwardMeanClockBound
import FixedMass.ScreeningClockEnvelope

/-! Backward integration with a decaying microscopic transient and a
constant bulk envelope. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

theorem integral_exp_forward_le {s T α : ℝ} (hα : 0 < α) :
    (∫ u in s..T,Real.exp (-α*(u-s))) ≤ α⁻¹ := by
  have hD (u : ℝ) : HasDerivAt (fun v ↦ -(α⁻¹)*Real.exp (-α*(v-s))) (Real.exp (-α*(u-s))) u := by
    have h := ((((hasDerivAt_id u).sub_const s).const_mul (-α)).exp).const_mul (-(α⁻¹))
    convert h using 1
    field_simp [hα.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hD u)
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
  simp only [sub_self,mul_zero,Real.exp_zero,mul_one,sub_neg_eq_add]
  linarith only [mul_nonneg (inv_nonneg.mpr hα.le) (Real.exp_nonneg (-α*(T-s)))]

set_option maxHeartbeats 850000 in
theorem backward_mean_transient_integral_le {s T U V : ℝ} (hs : s ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (∫ u in s..T,Real.exp (-2*(u-s))*(U+V*Real.exp (-2*u))) ≤
      (U+V*Real.exp (-2*s))/2 := by
  have hw : Continuous (fun u ↦ Real.exp (-2*(u-s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hD : Continuous (fun u ↦ U+V*Real.exp (-2*u)) :=
    continuous_const.add (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hBound (u : ℝ) (hu : u ∈ Icc s T) : U+V*Real.exp (-2*u) ≤ U+V*Real.exp (-2*s) :=
    add_le_add_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu.1])) hV) U
  have h := intervalIntegral.integral_mono_on (μ := volume) hs ((hw.mul hD).intervalIntegrable s T)
    ((hw.mul continuous_const).intervalIntegrable s T) (fun u hu ↦
      mul_le_mul_of_nonneg_left (hBound u hu) (Real.exp_nonneg _))
  rw [intervalIntegral.integral_mul_const] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (integral_exp_forward_le (α := 2) (by norm_num))
    (add_nonneg hU (mul_nonneg hV (Real.exp_nonneg _)))).trans_eq ?_)
  ring

set_option maxHeartbeats 1700000 in
theorem backwardComplexMeanClock_bound_of_transient (n : ℕ) {t : ℕ → ℝ} (ht : Monotone t)
    {a : ℕ → ℝ → ℂ} {T J U V : ℝ} (hT : t n ≤ T) (hJ : 0 ≤ J) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    let c (j : ℕ) := if j=n then T else t (j+1)
    (∀ j ≤ n, ContinuousOn (a j) (Icc (t j) (c j))) →
    (∀ j ≤ n, ∀ u ∈ Ioo (t j) (c j), DifferentiableAt ℝ (a j) u ∧
      ‖deriv (a j) u-2*a j u‖ ≤ U+V*Real.exp (-2*u)) →
    (∀ j < n, ‖a (j+1) (t (j+1))-a j (t (j+1))‖ ≤ J) →
    ∀ s ∈ Icc (t 0) T, ‖a (screeningClockPrefixIndex t n s) s‖ ≤
      Real.exp (-2*(T-s))*‖a n T‖+(U+V*Real.exp (-2*s))/2+(n : ℝ)*J := by
  intro c hC hA hJump s hs
  let E (j : ℕ) (u : ℝ) := deriv (a j) u-2*a j u
  let D (u : ℝ) := U+V*Real.exp (-2*u)
  have hD : Continuous D := continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hWeight : Continuous (fun u : ℝ ↦ (Real.exp (-2*u) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hDeriv (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : u ∈ Ioo (t j) (c j)) :
      HasDerivAt (a j) (2*a j u+E j u) u := by
    have h := (hA j hj u hu).1.hasDerivAt
    convert h using 1
    dsimp only [E]
    ring
  have hInt (j : ℕ) (hj : j ≤ n) :
      IntervalIntegrable (fun u ↦ (Real.exp (-2*u) : ℂ)*E j u) volume (t j) (c j) := by
    have hOrd : t j ≤ c j := by
      by_cases h : j=n
      · simpa only [c,h,if_pos rfl] using hT
      · simpa only [c,if_neg h] using ht (Nat.le_succ j)
    have hM : Measurable (fun u : Icc (t j) (c j) ↦ 2*a j u.1) :=
      (continuousOn_iff_continuous_restrict.mp (continuousOn_const.mul (hC j hj))).measurable
    have hI : IntervalIntegrable (E j) volume (t j) (c j) := intervalIntegrable_derivative_of_envelope
      hOrd (a j) _ hM (hD.intervalIntegrable _ _) (fun u hu ↦ (hA j hj u hu).2)
    exact hI.continuousOn_mul hWeight.continuousOn
  have hWeight' : Continuous (fun u ↦ Real.exp (-2*(u-s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hB := backwardComplexMeanClock_bound_at n ht hT hJ hs D hC hDeriv hInt
    (fun j hj u hu ↦ (hA j hj u hu).2) hJump ((hWeight'.mul hD).intervalIntegrable _ _)
  exact hB.trans (add_le_add_right (add_le_add_left (backward_mean_transient_integral_le hs.2 hU hV) _) _)

end FixedMass
