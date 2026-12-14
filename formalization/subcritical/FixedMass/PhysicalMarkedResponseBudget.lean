import FixedMass.PhysicalMarkedResponseCovariance

/-! A finite response budget with the decaying initial contribution
integrated over the whole logarithmic clock. -/

open Function MeasureTheory Set
open scoped BigOperators FixedMass Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem sum_intervalIntegral_norm_le_of_exp_envelope (n : ℕ) {time : ℕ → ℝ}
    (hMon : Monotone time) (hZero : time 0=0) {U V : ℝ} (hV : 0 ≤ V)
    (E : ℕ → ℝ → ℂ)
    (hI : ∀ i < n, IntervalIntegrable (E i) volume (time i) (time (i+1)))
    (hBound : ∀ i < n, ∀ s ∈ Icc (time i) (time (i+1)), ‖E i s‖ ≤ U+V*Real.exp (-s)) :
    (∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖) ≤ U*time n+V := by
  let F (s : ℝ) := U+V*Real.exp (-s)
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hEach (i : ℕ) (hi : i < n) :
      (∫ s in (time i)..(time (i+1)),‖E i s‖) ≤ ∫ s in (time i)..(time (i+1)),F s :=
    intervalIntegral.integral_mono_on (hMon (Nat.le_succ i)) (hI i hi).norm
      (hF.intervalIntegrable _ _) (hBound i hi)
  have hSum (k : ℕ) : (∑ i ∈ Finset.range k, ∫ s in (time i)..(time (i+1)),F s) =
      ∫ s in (time 0)..(time k), F s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable (time 0) (time k)) (hF.intervalIntegrable (time k) (time (k+1)))]
  have hAnti (s : ℝ) : HasDerivAt (fun u : ℝ => U*u-V*Real.exp (-u)) (F s) s := by
    have h := ((hasDerivAt_id s).const_mul U).sub ((((hasDerivAt_id s).neg).exp).const_mul V)
    convert h using 1 <;> simp only [F,id_eq] <;> ring
  refine (Finset.sum_le_sum (fun i hi => hEach i (Finset.mem_range.mp hi))).trans ?_
  rw [hSum,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hAnti s) (hF.intervalIntegrable _ _),hZero]
  simp only [mul_zero,neg_zero,Real.exp_zero,mul_one,zero_sub]
  have hExp : 0 ≤ V*Real.exp (-time n) := mul_nonneg hV (Real.exp_nonneg _)
  linarith only [hExp]

set_option maxHeartbeats 1300000 in
theorem sum_intervalIntegral_norm_le_of_exp_envelope_partial (n : ℕ) {time : ℕ → ℝ} {T : ℝ}
    (hMon : Monotone time) (hZero : time 0=0) (hnT : time n ≤ T) {U V : ℝ} (hV : 0 ≤ V)
    (E : ℕ → ℝ → ℂ) :
    let next (i : ℕ) := if i=n then T else time (i+1)
    (∀ i ≤ n, IntervalIntegrable (E i) volume (time i) (next i)) →
    (∀ i ≤ n, ∀ s ∈ Icc (time i) (next i), ‖E i s‖ ≤ U+V*Real.exp (-s)) →
    (∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
      (∫ s in (time n)..T,‖E n s‖) ≤ U*T+V := by
  intro next hI hBound
  let t (i : ℕ) := if i≤n then time i else T
  have ht (i : ℕ) (hi : i≤n) : t i = time i := if_pos hi
  have hT : t (n+1)=T := by simp [t]
  have htNext (i : ℕ) (hi : i≤n) : t (i+1) = next i := by
    rcases hi.lt_or_eq with hi' | hi'
    · rw [ht (i+1) (Nat.succ_le_of_lt hi')]
      exact (if_neg hi'.ne).symm
    · subst i
      simpa only [next,if_pos rfl] using hT
  have hMon' : Monotone t := by
    intro a b hab
    by_cases hbn : b≤n
    · rw [ht a (hab.trans hbn),ht b hbn]
      exact hMon hab
    · by_cases han : a≤n
      · rw [ht a han]
        change time a ≤ if b≤n then time b else T
        rw [if_neg hbn]
        exact (hMon han).trans hnT
      · simp only [t,if_neg han,if_neg hbn,le_refl]
  have hZero' : t 0=0 := (ht 0 (Nat.zero_le n)).trans hZero
  have h := sum_intervalIntegral_norm_le_of_exp_envelope (n+1) hMon' hZero' hV E
    (fun i hi => by
      have h := Nat.le_of_lt_succ hi
      simpa only [ht i h,htNext i h] using hI i h)
    (fun i hi s hs => by
      have h := Nat.le_of_lt_succ hi
      simp only [ht i h,htNext i h] at hs
      exact hBound i h s hs)
  rw [Finset.sum_range_succ,hT,ht n le_rfl] at h
  have hEq : (∑ i ∈ Finset.range n, ∫ s in (t i)..(t (i+1)),‖E i s‖) =
      ∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt (Finset.mem_range.mp hi)
    have h' := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [ht i h,ht (i+1) h']
  rw [hEq] at h
  exact h

end FixedMass
