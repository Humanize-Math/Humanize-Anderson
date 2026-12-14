import FixedMass.Flow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scalar estimates after summing the defects of the covariance
and response equations over their continuous pieces and jumps. -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace FixedMass

theorem backward_mean_integrating_factor {a error : ℝ → ℝ} {s T : ℝ} (hST : s ≤ T)
    (ha : ContinuousOn a (Icc s T))
    (hDeriv : ∀ t ∈ Ioo s T, HasDerivAt a (2 * a t + error t) t)
    (hInt : IntervalIntegrable (fun t ↦ Real.exp (-2 * t) * error t) volume s T) :
    (∫ t in s..T, Real.exp (-2 * t) * error t) =
      Real.exp (-2 * T) * a T - Real.exp (-2 * s) * a s := by
  have hC : ContinuousOn (fun t ↦ Real.exp (-2 * t) * a t) (Icc s T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ha
  have hD (t : ℝ) (ht : t ∈ Ioo s T) :
      HasDerivAt (fun u ↦ Real.exp (-2 * u) * a u) (Real.exp (-2 * t) * error t) t := by
    have hExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (Real.exp (-2 * t) * (-2)) t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (-2)).exp)
    convert hExp.mul (hDeriv t ht) using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hST hC hD hInt

open scoped BigOperators in
/-- The integrated defect across a finite set of modifications. Each
piece provides its left and right limits at its two endpoints. -/
theorem backward_mean_integrating_factor_with_jumps (n : ℕ) {time : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    {error : ℝ → ℝ} (hMon : Monotone time)
    (hC : ∀ i < n, ContinuousOn (a i) (Icc (time i) (time (i + 1))))
    (hDeriv : ∀ i < n, ∀ t ∈ Ioo (time i) (time (i + 1)), HasDerivAt (a i) (2 * a i t + error t) t)
    (hInt : ∀ i < n, IntervalIntegrable (fun t ↦ Real.exp (-2 * t) * error t) volume (time i) (time (i + 1))) :
    Real.exp (-2 * time n) * a n (time n) - Real.exp (-2 * time 0) * a 0 (time 0) =
      (∫ t in (time 0)..(time n), Real.exp (-2 * t) * error t) +
        ∑ i ∈ Finset.range n, Real.exp (-2 * time (i + 1)) * (a (i + 1) (time (i + 1)) - a i (time (i + 1))) := by
  let F (i : ℕ) := Real.exp (-2 * time i) * a i (time i)
  have hSeg (i : ℕ) (hi : i < n) := backward_mean_integrating_factor
    (hMon (Nat.le_succ i)) (hC i hi) (hDeriv i hi) (hInt i hi)
  have hSumI : (∑ i ∈ Finset.range n, ∫ t in (time i)..(time (i + 1)), Real.exp (-2 * t) * error t) =
      ∫ t in (time 0)..(time n), Real.exp (-2 * t) * error t :=
    intervalIntegral.sum_integral_adjacent_intervals hInt
  have hTel (k : ℕ) : (∑ i ∈ Finset.range k, (F (i + 1) - F i)) = F k - F 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  change F n - F 0 = _
  rw [← hSumI, ← Finset.sum_add_distrib, ← hTel n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hSeg i (Finset.mem_range.mp hi)]
  dsimp only [F]
  ring

/-- The integral Grönwall estimate applies to a piecewise continuous
error with jumps. Only its integral upper envelope is differentiated. -/
theorem integral_error_le_exp {f : ℝ → ℝ} {T δ K : ℝ} (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hI : IntervalIntegrable f volume 0 T)
    (hf : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hDefect : ∀ s ∈ Icc 0 T, f s ≤ δ + K * ∫ u in (0 : ℝ)..s, f u) :
    ∀ s ∈ Icc 0 T, f s ≤ δ * Real.exp (K * s) := by
  let g (s : ℝ) := δ + K * ∫ u in (0 : ℝ)..s, f u
  have hg : ContinuousOn g (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact continuousOn_const.add
      (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval (intervalIntegrable_iff'.mp hI)))
  let clamp (s : ℝ) : ℝ := max 0 (min T s)
  have hClamp (s : ℝ) : clamp s ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hClampId (s : ℝ) (hs : s ∈ Icc 0 T) : clamp s = s := by
    dsimp only [clamp]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  let G := g ∘ clamp
  have hG : Continuous G := hg.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) hClamp
  have hGg (s : ℝ) (hs : s ∈ Icc 0 T) : G s = g s := by
    exact congrArg g (hClampId s hs)
  let w (s : ℝ) := δ + K * ∫ u in (0 : ℝ)..s, G u
  have hW (s : ℝ) : HasDerivAt w (K * G s) s := by
    have hD := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 s)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
    simpa only [w, zero_add] using (hasDerivAt_const s δ).add (hD.const_mul K)
  have hG₀ (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ G s :=
    (hf s hs).trans ((hDefect s hs).trans_eq (hGg s hs).symm)
  have hGw (s : ℝ) (hs : s ∈ Icc 0 T) : G s ≤ w s := by
    rw [hGg s hs]
    apply add_le_add_left (mul_le_mul_of_nonneg_left ?_ hK)
    apply intervalIntegral.integral_mono_on hs.1
      (hI.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2))
      (hG.intervalIntegrable 0 s)
    intro u hu
    have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hs.2⟩
    exact (hDefect u hu').trans_eq (hGg u hu').symm
  have hW₀ : ‖w 0‖ ≤ δ := by simp [w, Real.norm_of_nonneg hδ]
  have hWc : Continuous w := continuous_iff_continuousAt.mpr fun s ↦ (hW s).continuousAt
  have hWder (s : ℝ) (hs : s ∈ Ico 0 T) : ‖K * G s‖ ≤ K * ‖w s‖ + 0 := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    rw [add_zero, Real.norm_of_nonneg (mul_nonneg hK (hG₀ s hs')),
      Real.norm_of_nonneg ((hG₀ s hs').trans (hGw s hs'))]
    exact mul_le_mul_of_nonneg_left (hGw s hs') hK
  intro s hs
  have hEstimate := norm_le_gronwallBound_of_norm_deriv_right_le hWc.continuousOn
    (fun s _ ↦ (hW s).hasDerivWithinAt) hW₀ hWder s hs
  rw [sub_zero, gronwallBound_ε0] at hEstimate
  exact (hDefect s hs).trans ((hGg s hs).symm.le.trans
    ((hGw s hs).trans ((le_abs_self _).trans hEstimate)))

end FixedMass
