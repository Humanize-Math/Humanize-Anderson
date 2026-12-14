import FixedMass.PhysicalBackwardMassIntegral
import FixedMass.ScreeningClockIntegral

/-! A backward bound with the jumps at the actual screening times.
Only the error on each open clock interval enters the integral. -/

open Filter Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000 in
theorem backwardComplexMeanClock_bound (n : ℕ) {t : ℕ → ℝ} (ht : Monotone t)
    {a E : ℕ → ℝ → ℂ} {T J : ℝ} (hT : t n ≤ T) (hJ : 0 ≤ J) (D : ℝ → ℝ) :
    let c (j : ℕ) := if j=n then T else t (j+1)
    (∀ j ≤ n, ContinuousOn (a j) (Icc (t j) (c j))) →
    (∀ j ≤ n, ∀ u ∈ Ioo (t j) (c j), HasDerivAt (a j) (2*a j u+E j u) u) →
    (∀ j ≤ n, IntervalIntegrable (fun u ↦ (Real.exp (-2*u) : ℂ)*E j u) volume (t j) (c j)) →
    (∀ j ≤ n, ∀ u ∈ Ioo (t j) (c j), ‖E j u‖ ≤ D u) →
    (∀ j < n, ‖a (j+1) (t (j+1))-a j (t (j+1))‖ ≤ J) →
    IntervalIntegrable (fun u ↦ Real.exp (-2*(u-t 0))*D u) volume (t 0) T →
    ‖a 0 (t 0)‖ ≤ Real.exp (-2*(T-t 0))*‖a n T‖+
      (∫ u in (t 0)..T,Real.exp (-2*(u-t 0))*D u)+(n : ℝ)*J := by
  intro c hC hA hI hE hJump hD
  let F (j : ℕ) (u : ℝ) := (Real.exp (-2*u) : ℂ)*E j u
  let G (u : ℝ) := F (screeningClockPrefixIndex t n u) u
  let Jc (j : ℕ) := (Real.exp (-2*t (j+1)) : ℂ)*(a (j+1) (t (j+1))-a j (t (j+1)))
  obtain ⟨hGI,hG⟩ := intervalIntegrable_integral_screeningClockCurve t ht n hT F hI
  have hEq := backward_complex_mean_integrating_factor_with_jumps n ht hT hC hA hI
  change (Real.exp (-2*T) : ℂ)*a n T-(Real.exp (-2*t 0) : ℂ)*a 0 (t 0) =
    (∫ u in (t n)..T,F n u)+∑ j ∈ Finset.range n,((∫ u in (t j)..(t (j+1)),F j u)+Jc j) at hEq
  rw [Finset.sum_add_distrib,← add_assoc,← hG] at hEq
  let w (u : ℝ) := Real.exp (-2*(u-t 0))
  have hW (u : ℝ) : (Real.exp (2*t 0) : ℂ)*(Real.exp (-2*u) : ℂ) = (w u : ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  have hW0 : w (t 0) = 1 := by simp only [w,sub_self,mul_zero,Real.exp_zero]
  have hNormEq : a 0 (t 0) = (w T : ℂ)*a n T-
      (∫ u in (t 0)..T,(w u : ℂ)*E (screeningClockPrefixIndex t n u) u)-
      ∑ j ∈ Finset.range n,(w (t (j+1)) : ℂ)*(a (j+1) (t (j+1))-a j (t (j+1))) := by
    have h := congrArg ((Real.exp (2*t 0) : ℂ)*·) hEq
    simp only [mul_add,mul_sub,Finset.mul_sum] at h
    rw [← intervalIntegral.integral_const_mul] at h
    simp only [G,F,Jc,← mul_assoc,hW,hW0,Complex.ofReal_one,one_mul] at h
    linear_combination -h
  have hI' : IntervalIntegrable (fun u ↦ (w u : ℂ)*E (screeningClockPrefixIndex t n u) u) volume (t 0) T := by
    have hh := hGI.const_mul (Real.exp (2*t 0) : ℂ)
    simpa only [F,← mul_assoc,hW] using hh
  have hGle : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc (t 0) T),
      ‖(w u : ℂ)*E (screeningClockPrefixIndex t n u) u‖ ≤ w u*D u := by
    have hNe (x : ℝ) : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x := by simp [ae_iff]
    have hAvoid (j : ℕ) : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc (t 0) T), u ≠ t j :=
      ae_restrict_of_ae (hNe (t j))
    have hAvoidT : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc (t 0) T), u ≠ T :=
      ae_restrict_of_ae (hNe T)
    filter_upwards [ae_all_iff.2 hAvoid,hAvoidT,ae_restrict_mem measurableSet_Ioc] with u hu hne hU
    let j := screeningClockPrefixIndex t n u
    have hj : j ≤ n := screeningClockPrefixIndex_le t n u
    have hU' := screeningClockPrefixIndex_mem_interval (n := n) (t := t) (T := T) ⟨hU.1.le,hU.2⟩
    change u ∈ Icc (t j) (c j) at hU'
    have hU'' : u ∈ Ioo (t j) (c j) := by
      refine ⟨lt_of_le_of_ne hU'.1 (hu j).symm,lt_of_le_of_ne hU'.2 ?_⟩
      by_cases h : j=n
      · simpa only [c,if_pos h] using hne
      · simpa only [c,if_neg h] using hu (j+1)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hE j hj u hU'') (Real.exp_nonneg _)
  have hST : t 0 ≤ T := (ht (Nat.zero_le n)).trans hT
  have hIntle : ‖∫ u in (t 0)..T,(w u : ℂ)*E (screeningClockPrefixIndex t n u) u‖ ≤
      ∫ u in (t 0)..T,w u*D u := by
    refine (intervalIntegral.norm_integral_le_integral_norm hST).trans ?_
    rw [intervalIntegral.integral_of_le hST,intervalIntegral.integral_of_le hST]
    exact integral_mono_ae hI'.norm.1 hD.1 hGle
  have hJle : ‖∑ j ∈ Finset.range n,(w (t (j+1)) : ℂ)*(a (j+1) (t (j+1))-a j (t (j+1)))‖ ≤
      (n : ℝ)*J := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range n,J := by
        apply Finset.sum_le_sum
        intro j hj
        have hw : w (t (j+1)) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have h := ht (Nat.zero_le (j+1))
          linarith)
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hJump j (Finset.mem_range.mp hj))
      _ = _ := by simp
  rw [hNormEq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hIntle)) hJle)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]

set_option maxHeartbeats 1500000 in
theorem backwardComplexMeanClock_bound_at (n : ℕ) {t : ℕ → ℝ} (ht : Monotone t)
    {a E : ℕ → ℝ → ℂ} {T J s : ℝ} (hT : t n ≤ T) (hJ : 0 ≤ J) (hs : s ∈ Icc (t 0) T)
    (D : ℝ → ℝ) :
    let c (j : ℕ) := if j=n then T else t (j+1)
    let l := screeningClockPrefixIndex t n s
    (∀ j ≤ n, ContinuousOn (a j) (Icc (t j) (c j))) →
    (∀ j ≤ n, ∀ u ∈ Ioo (t j) (c j), HasDerivAt (a j) (2*a j u+E j u) u) →
    (∀ j ≤ n, IntervalIntegrable (fun u ↦ (Real.exp (-2*u) : ℂ)*E j u) volume (t j) (c j)) →
    (∀ j ≤ n, ∀ u ∈ Ioo (t j) (c j), ‖E j u‖ ≤ D u) →
    (∀ j < n, ‖a (j+1) (t (j+1))-a j (t (j+1))‖ ≤ J) →
    IntervalIntegrable (fun u ↦ Real.exp (-2*(u-s))*D u) volume s T →
    ‖a l s‖ ≤ Real.exp (-2*(T-s))*‖a n T‖+
      (∫ u in s..T,Real.exp (-2*(u-s))*D u)+(n : ℝ)*J := by
  intro c l hC hA hI hE hJump hD
  let k := n-l
  let d (j : ℕ) := if j=0 then s else max s (t (l+j))
  have hl : l ≤ n := screeningClockPrefixIndex_le t n s
  have hl' : s ∈ Icc (t l) (c l) := screeningClockPrefixIndex_mem_interval hs
  have hLater (j : ℕ) (hln : l < n) (hj : j ≠ 0) : d j = t (l+j) := by
    rw [show d j = max s (t (l+j)) from if_neg hj,max_eq_right]
    exact (screeningClockPrefixIndex_lt_next hln).le.trans (ht (by omega))
  have hM : Monotone d := by
    intro i j hij
    by_cases hj : j=0
    · have hi : i=0 := by omega
      simp only [hi,hj,le_refl]
    by_cases hi : i=0
    · simpa only [d,if_pos hi,if_neg hj] using le_max_left s (t (l+j))
    · simpa only [d,if_neg hi,if_neg hj] using max_le_max_left s (ht (Nat.add_le_add_left hij l))
  have hEnd : d k ≤ T := by
    by_cases hk : k=0
    · simpa only [d,if_pos hk] using hs.2
    · rwa [hLater k (by omega) hk,show l+k=n by omega]
  have hD₀ : d 0=s := if_pos rfl
  let e (j : ℕ) := if j=k then T else d (j+1)
  have hRight (j : ℕ) (hj' : j ≤ k) : e j = c (l+j) := by
    by_cases hj : j=k
    · have he : l+j=n := by omega
      simp only [e,c,if_pos hj,if_pos he]
    · have he : l+j ≠ n := by omega
      simp only [e,c,if_neg hj,if_neg he,hLater (j+1) (by omega) (Nat.succ_ne_zero _),Nat.add_assoc]
  have hLeft (j : ℕ) : t (l+j) ≤ d j := by
    by_cases hj : j=0
    · simpa only [d,hj,if_pos rfl,Nat.add_zero] using hl'.1
    · simpa only [d,if_neg hj] using le_max_right s (t (l+j))
  have hSeg (j : ℕ) (hj : j ≤ k) : d j ≤ e j := by
    by_cases h : j=k
    · simpa only [e,h,if_pos rfl] using hEnd
    · simpa only [e,if_neg h] using hM (Nat.le_succ j)
  have hCC (j : ℕ) (hj : j ≤ k) : ContinuousOn (a (l+j)) (Icc (d j) (e j)) := by
    rw [hRight j hj]
    exact (hC (l+j) (by omega)).mono (Icc_subset_Icc_left (hLeft j))
  have hAA (j : ℕ) (hj : j ≤ k) (u : ℝ) (hu : u ∈ Ioo (d j) (e j)) :
      HasDerivAt (a (l+j)) (2*a (l+j) u+E (l+j) u) u :=
    hA (l+j) (by omega) u ⟨(hLeft j).trans_lt hu.1,(hRight j hj) ▸ hu.2⟩
  have hII (j : ℕ) (hj : j ≤ k) : IntervalIntegrable (fun u ↦ (Real.exp (-2*u) : ℂ)*E (l+j) u)
      volume (d j) (e j) := by
    have hOrd : t (l+j) ≤ c (l+j) := (hLeft j).trans ((hSeg j hj).trans_eq (hRight j hj))
    refine (hI (l+j) (by omega)).mono_set ?_
    rw [uIcc_of_le (hSeg j hj),uIcc_of_le hOrd,hRight j hj]
    exact Icc_subset_Icc_left (hLeft j)
  have hEE (j : ℕ) (hj : j ≤ k) (u : ℝ) (hu : u ∈ Ioo (d j) (e j)) : ‖E (l+j) u‖ ≤ D u :=
    hE (l+j) (by omega) u ⟨(hLeft j).trans_lt hu.1,(hRight j hj) ▸ hu.2⟩
  have hJJ (j : ℕ) (hj : j < k) : ‖a (l+(j+1)) (d (j+1))-a (l+j) (d (j+1))‖ ≤ J := by
    rw [hLater (j+1) (by omega) (Nat.succ_ne_zero _),← Nat.add_assoc]
    exact hJump (l+j) (by omega)
  have hB := backwardComplexMeanClock_bound k hM (a := fun j ↦ a (l+j)) (E := fun j ↦ E (l+j))
    hEnd hJ D hCC hAA hII hEE hJJ (by simpa only [hD₀] using hD)
  simp only [hD₀,Nat.add_zero,show l+k=n by omega] at hB
  exact hB.trans (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k ≤ n)) hJ) _)

end FixedMass
