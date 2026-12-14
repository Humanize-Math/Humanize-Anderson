import FixedMass.FlowStability

/-! Backward integration of the mean/covariance combination in the
complex-valued physical zero-mode coordinates. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

theorem backward_complex_mean_integrating_factor {a error : ℝ → ℂ} {s T : ℝ} (hST : s ≤ T)
    (ha : ContinuousOn a (Icc s T))
    (hDeriv : ∀ t ∈ Ioo s T, HasDerivAt a (2*a t+error t) t)
    (hInt : IntervalIntegrable (fun t ↦ (Real.exp (-2*t) : ℂ)*error t) volume s T) :
    (∫ t in s..T,(Real.exp (-2*t) : ℂ)*error t) =
      (Real.exp (-2*T) : ℂ)*a T-(Real.exp (-2*s) : ℂ)*a s := by
  have hC : ContinuousOn (fun t ↦ (Real.exp (-2*t) : ℂ)*a t) (Icc s T) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.mul ha
  have hD (t : ℝ) (ht : t ∈ Ioo s T) :
      HasDerivAt (fun u ↦ (Real.exp (-2*u) : ℂ)*a u) ((Real.exp (-2*t) : ℂ)*error t) t := by
    have hExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2*u)) (Real.exp (-2*t)*(-2)) t := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul (-2)).exp)
    have h₀ := hExp.ofReal_comp
    convert h₀.mul (hDeriv t ht) using 1
    push_cast
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hST hC hD hInt

theorem backward_complex_mean_integrating_factor_with_jumps (n : ℕ)
    {t : ℕ → ℝ} {a E : ℕ → ℝ → ℂ} (ht : Monotone t) {T : ℝ} (hT : t n ≤ T)
    (hC : ∀ j ≤ n, ContinuousOn (a j) (Icc (t j) (if j=n then T else t (j+1))))
    (hD : ∀ j ≤ n, ∀ s ∈ Ioo (t j) (if j=n then T else t (j+1)),
      HasDerivAt (a j) (2*a j s+E j s) s)
    (hI : ∀ j ≤ n, IntervalIntegrable (fun s ↦ (Real.exp (-2*s) : ℂ)*E j s) volume
      (t j) (if j=n then T else t (j+1))) :
    (Real.exp (-2*T) : ℂ)*a n T-(Real.exp (-2*t 0) : ℂ)*a 0 (t 0) =
      (∫ s in (t n)..T,(Real.exp (-2*s) : ℂ)*E n s)+∑ j ∈ Finset.range n,
        ((∫ s in (t j)..(t (j+1)),(Real.exp (-2*s) : ℂ)*E j s)+
          (Real.exp (-2*t (j+1)) : ℂ)*(a (j+1) (t (j+1))-a j (t (j+1)))) := by
  let F (j : ℕ) := (Real.exp (-2*t j) : ℂ)*a j (t j)
  have hSeg (j : ℕ) (hj : j < n) :
      (∫ s in (t j)..(t (j+1)),(Real.exp (-2*s) : ℂ)*E j s) =
        (Real.exp (-2*t (j+1)) : ℂ)*a j (t (j+1))-F j :=
    backward_complex_mean_integrating_factor (ht (Nat.le_succ j))
      (by simpa only [if_neg hj.ne] using hC j hj.le)
      (by simpa only [if_neg hj.ne] using hD j hj.le)
      (by simpa only [if_neg hj.ne] using hI j hj.le)
  have hLast : (∫ s in (t n)..T,(Real.exp (-2*s) : ℂ)*E n s) =
      (Real.exp (-2*T) : ℂ)*a n T-F n :=
    backward_complex_mean_integrating_factor hT
      (by simpa only [if_pos rfl] using hC n le_rfl)
      (by simpa only [if_pos rfl] using hD n le_rfl)
      (by simpa only [if_pos rfl] using hI n le_rfl)
  have hTel (k : ℕ) : (∑ j ∈ Finset.range k,(F (j+1)-F j)) = F k-F 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have he (j : ℕ) (hj : j ∈ Finset.range n) :
      (∫ s in (t j)..(t (j+1)),(Real.exp (-2*s) : ℂ)*E j s)+
          (Real.exp (-2*t (j+1)) : ℂ)*(a (j+1) (t (j+1))-a j (t (j+1))) = F (j+1)-F j := by
    rw [hSeg j (Finset.mem_range.mp hj)]
    dsimp only [F]
    ring
  rw [hLast,Finset.sum_congr rfl he,hTel]
  change _-F 0 = _
  ring

end FixedMass
