import Critical.CapGrowth

/-!
# From the scalar mean to a normalized cap run

The knots are absolute logarithmic radii. On each closed subinterval the
mean has its value before the next insertion at the right endpoint. The
node value records the mean after that insertion. Equal consecutive
times therefore accommodate a jump at either endpoint. The common q is
fixed for the entire run.
-/
noncomputable section
namespace Critical.Cap
open Set

structure Radial (B q a b R : ℝ) where
  k : ℕ
  t : ℕ → ℝ
  m : ℕ → ℝ
  M : ℕ → ℝ → ℝ
  M' : ℕ → ℝ → ℝ
  e : ℕ → ℝ
  A : ℝ
  qpos : 0 < q
  nonneg : 0 ≤ A
  large : 100*(A+1) < B
  small : (∑ i ∈ Finset.range k, e i) ≤ 1
  ordered : Monotone t
  ratio : R = Real.exp (2*(t k - t 0))
  first : a = Real.exp (2*t 0) * m 0
  last : b = Real.exp (2*t k) * m k
  start : ∀ i < k, M i (t i) = m i
  continuous : ∀ i < k, ContinuousOn (M i) (Icc (t i) (t (i+1)))
  derivative : ∀ i < k, ∀ u ∈ Ioo (t i) (t (i+1)), HasDerivAt (M i) (M' i u) u
  drift : ∀ i < k, ∀ u ∈ Ioo (t i) (t (i+1)), Real.exp (2*u) * |M' i u| ≤ A*q
  jump : ∀ i < k, Real.exp (2*t (i+1)) * |m (i+1) - M i (t (i+1))| ≤ e i * q

namespace Radial
variable {B q a b R : ℝ} (h : Radial B q a b R)

def J : ℝ := ∑ i ∈ Finset.range h.k, h.e i

theorem J_nonneg : 0 ≤ h.J := by
  refine Finset.sum_nonneg fun i hi => nonneg_of_mul_nonneg_left ?_ h.qpos
  exact (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (h.jump i (Finset.mem_range.mp hi))

theorem cost : h.A/2 + h.J ≤ B/10 := by
  unfold J
  linarith only [h.nonneg,h.large,h.small]

private def value (i : ℕ) (u : ℝ) : ℝ :=
  Real.exp (2*(u+h.t 0)) * h.M i (u+h.t 0) / q

private def slope (i : ℕ) (u : ℝ) : ℝ :=
  2 * h.value i u + Real.exp (2*(u+h.t 0)) * h.M' i (u+h.t 0) / q

private theorem value_continuous (i : ℕ) (hi : i < h.k) :
    ContinuousOn (h.value i) (Icc (h.t i-h.t 0) (h.t (i+1)-h.t 0)) := by
  have hm : ContinuousOn (fun u => h.M i (u+h.t 0))
      (Icc (h.t i-h.t 0) (h.t (i+1)-h.t 0)) := by
    refine (h.continuous i hi).comp (continuous_id.add continuous_const).continuousOn ?_
    intro u hu
    exact ⟨sub_le_iff_le_add.mp hu.1,le_sub_iff_add_le.mp hu.2⟩
  exact (ContinuousOn.mul (show Continuous (fun u : ℝ => Real.exp (2*(u+h.t 0)))
    by fun_prop).continuousOn hm).div_const q

private theorem value_derivative (i : ℕ) (hi : i < h.k) (u : ℝ)
    (hu : u ∈ Ioo (h.t i-h.t 0) (h.t (i+1)-h.t 0)) :
    HasDerivAt (h.value i) (h.slope i u) u ∧ |h.slope i u - 2*h.value i u| ≤ h.A := by
  have hv : u+h.t 0 ∈ Ioo (h.t i) (h.t (i+1)) :=
    ⟨sub_lt_iff_lt_add.mp hu.1,lt_sub_iff_add_lt.mp hu.2⟩
  constructor
  · have hs := (hasDerivAt_id' u).add_const (h.t 0)
    have hm := (h.derivative i hi _ hv).comp u hs
    convert (((hs.const_mul 2).exp.mul hm).div_const q) using 1
    unfold slope value
    simp only [Function.comp_apply]
    ring
  · rw [slope,add_sub_cancel_left,abs_div,abs_of_pos h.qpos,abs_mul,
      abs_of_pos (Real.exp_pos _),div_le_iff₀ h.qpos]
    exact h.drift i hi _ hv

theorem run : Run h.A h.J (a/q) (b/q) R := by
  let t (i : ℕ) := h.t i - h.t 0
  let z (i : ℕ) := Real.exp (2*h.t i) * h.m i / q
  refine ⟨h.nonneg,h.k,t,z,h.e,h.value,h.slope,sub_self _,
    fun _ _ hij => sub_le_sub_right (h.ordered hij) _,h.ratio,?_,?_,le_rfl,?_⟩
  · exact congrArg (· / q) h.first.symm
  · exact congrArg (· / q) h.last.symm
  · intro i hi
    refine ⟨?_,h.value_continuous i hi,h.value_derivative i hi,?_⟩
    · simp only [value,t,z,sub_add_cancel,h.start i hi]
    · simp only [value,t,z,sub_add_cancel]
      rw [← sub_div,← mul_sub,abs_div,abs_of_pos h.qpos,abs_mul,
        abs_of_pos (Real.exp_pos _),div_le_iff₀ h.qpos]
      exact h.jump i hi

/-- In the original normalization, the two errors are A q/2 from
smooth motion and J q from all insertion times together. -/
theorem growth : R*(|a|-h.A*q/2-h.J*q) ≤ |b| := by
  have hg := h.run.growth
  rw [abs_div,abs_div,abs_of_pos h.qpos,le_div_iff₀ h.qpos] at hg
  refine le_trans (le_of_eq ?_) hg
  field_simp [h.qpos.ne']
  ring

end Radial
end Critical.Cap
