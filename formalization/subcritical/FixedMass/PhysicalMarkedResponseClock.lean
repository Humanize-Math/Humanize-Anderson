import FixedMass.PhysicalMarkedMeanDefect
import FixedMass.FlowStability
import Mathlib.Analysis.Complex.RealDeriv

/-! The integrating factor controls the marked response through its
actual continuous error budget and the genuine discrete jumps. -/

open Filter Function MeasureTheory Set
open scoped BigOperators Interval FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem marked_response_integrating_factor_segment {A rate : ℝ → ℝ} {j E : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (hj : ContinuousOn j (Icc a b))
    (hAd : ∀ s ∈ Ioo a b, HasDerivAt A (rate s) s)
    (hjd : ∀ s ∈ Ioo a b, HasDerivAt j ((rate s:ℂ)*j s+E s) s)
    (hI : IntervalIntegrable (fun s => (Real.exp (-A s):ℂ)*E s) volume a b) :
    (∫ s in a..b,(Real.exp (-A s):ℂ)*E s) = (Real.exp (-A b):ℂ)*j b-(Real.exp (-A a):ℂ)*j a := by
  let w (s : ℝ) : ℂ := Real.exp (-A s)
  have hw : ContinuousOn w (Icc a b) := Complex.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn hA.neg)
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (fun v => w v*j v) (w s*E s) s := by
    have hW := ((hAd s hs).neg.exp).ofReal_comp
    have h := hW.mul (hjd s hs)
    apply h.congr_deriv
    dsimp only [w]
    push_cast
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hw.mul hj) hd hI

set_option maxHeartbeats 2100000 in
theorem marked_response_integrating_factor_le (n : ℕ) {time : ℕ → ℝ} (hMon : Monotone time)
    (hZero : time 0 = 0) {A rate : ℝ → ℝ} {j E : ℕ → ℝ → ℂ} {B : ℝ}
    (hA₀ : A 0 = 0) (hA : ContinuousOn A (Icc 0 (time n)))
    (hApos : ∀ s ∈ Icc 0 (time n), 0 ≤ A s) (hAB : A (time n) ≤ B)
    (hAd : ∀ i < n, ∀ s ∈ Ioo (time i) (time (i+1)), HasDerivAt A (rate s) s)
    (hj : ∀ i < n, ContinuousOn (j i) (Icc (time i) (time (i+1))))
    (hjd : ∀ i < n, ∀ s ∈ Ioo (time i) (time (i+1)), HasDerivAt (j i) ((rate s:ℂ)*j i s+E i s) s)
    (hI : ∀ i < n, IntervalIntegrable (E i) volume (time i) (time (i+1)))
    (hIw : ∀ i < n, IntervalIntegrable (fun s => (Real.exp (-A s):ℂ)*E i s) volume (time i) (time (i+1))) :
    ‖j n (time n)-(Real.exp (A (time n)):ℂ)‖ ≤ Real.exp B*
      (‖j 0 0-1‖+(∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
        ∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖) := by
  let w (s : ℝ) : ℂ := Real.exp (-A s)
  let Z (i : ℕ) := w (time i)*j i (time i)
  let X (i : ℕ) := ∫ s in (time i)..(time (i+1)),w s*E i s
  let Y (i : ℕ) := w (time (i+1))*(j (i+1) (time (i+1))-j i (time (i+1)))
  have hStart (i : ℕ) : 0 ≤ time i := by rw [← hZero]; exact hMon (Nat.zero_le _)
  have hIn (i : ℕ) (hi : i < n) : Icc (time i) (time (i+1)) ⊆ Icc 0 (time n) :=
    Icc_subset_Icc (hStart i) (hMon (Nat.succ_le_of_lt hi))
  have hW (s : ℝ) (hs : s ∈ Icc 0 (time n)) : ‖w s‖ ≤ 1 := by
    dsimp only [w]
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (hApos s hs))
  have hStep (i : ℕ) (hi : i < n) : Z (i+1)-Z i = X i+Y i := by
    have h := marked_response_integrating_factor_segment (hMon (Nat.le_succ i))
      (hA.mono (hIn i hi)) (hj i hi) (hAd i hi) (hjd i hi) (hIw i hi)
    dsimp only [Z,X,Y]
    rw [h]
    ring
  have hTel (k : ℕ) : (∑ i ∈ Finset.range k, (Z (i+1)-Z i)) = Z k-Z 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have hZ : Z n-Z 0 = (∑ i ∈ Finset.range n,X i)+∑ i ∈ Finset.range n,Y i := by
    rw [← hTel n,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hStep i (Finset.mem_range.mp hi)
  have hXi (i : ℕ) (hi : i < n) : ‖X i‖ ≤ ∫ s in (time i)..(time (i+1)),‖E i s‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (hMon (Nat.le_succ i))).trans ?_
    refine intervalIntegral.integral_mono_on (hMon (Nat.le_succ i)) (hIw i hi).norm (hI i hi).norm fun s hs => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW s (hIn i hi hs))
  have hYi (i : ℕ) (hi : i < n) : ‖Y i‖ ≤ ‖j (i+1) (time (i+1))-j i (time (i+1))‖ := by
    dsimp only [Y]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW _ ((hIn i hi) ⟨hMon (Nat.le_succ i),le_rfl⟩))
  have hInit : Z 0 = j 0 0 := by simp only [Z,w,hZero,hA₀,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  have hTotal : ‖Z n-1‖ ≤ ‖j 0 0-1‖+
      (∑ i ∈ Finset.range n, ∫ s in (time i)..(time (i+1)),‖E i s‖)+
        ∑ i ∈ Finset.range n, ‖j (i+1) (time (i+1))-j i (time (i+1))‖ := by
    have hEq : Z n-1 = (Z 0-1)+((∑ i ∈ Finset.range n,X i)+∑ i ∈ Finset.range n,Y i) := by rw [← hZ]; ring
    rw [hEq,hInit]
    exact ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hXi i (Finset.mem_range.mp hi)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hYi i (Finset.mem_range.mp hi))))) _)).trans_eq (by ring)
  have hUnit : (Real.exp (A (time n)):ℂ)*w (time n) = 1 := by
    dsimp only [w]
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  have hEq : j n (time n)-(Real.exp (A (time n)):ℂ) = (Real.exp (A (time n)):ℂ)*(Z n-1) := by
    rw [mul_sub]
    simp only [Z,← mul_assoc,hUnit,one_mul,mul_one]
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (Real.exp_le_exp.mpr hAB) hTotal (norm_nonneg _) (Real.exp_nonneg _)

end FixedMass
