import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A bounded sequence with small centered second differences has a
controlled first difference over any finite block. -/

open scoped BigOperators

namespace FixedMass

theorem abs_firstDifference_le_of_bounded_secondDifference
    (f : ℕ → ℝ) {m : ℕ} (hm : 0 < m) {M D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ i ≤ m, |f i| ≤ M)
    (hDiff : ∀ i, i+1 < m → |f (i+2)-2*f (i+1)+f i| ≤ D) :
    |f 1-f 0| ≤ 2*M/(m:ℝ)+(m:ℝ)*D := by
  let step (i : ℕ) := f (i+1)-f i
  have hStep (i : ℕ) (hi : i < m) : |step i-step 0| ≤ (i:ℝ)*D := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (Nat.lt_of_succ_lt hi)
      have hNext := hDiff i hi
      have hEq : step (i+1)-step i = f (i+2)-2*f (i+1)+f i := by dsimp only [step]; ring
      rw [show step (i+1)-step 0 = (step (i+1)-step i)+(step i-step 0) by ring]
      have hDelta : |step (i+1)-step i| ≤ D := by rw [hEq]; exact hNext
      exact (abs_add _ _).trans ((add_le_add hDelta h).trans_eq (by push_cast; ring))
  have hSumStep (k : ℕ) : (∑ i ∈ Finset.range k, step i) = f k-f 0 := by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,ih]
      dsimp only [step]
      ring
  have hSum : (∑ i ∈ Finset.range m, step 0) =
      (f m-f 0)+(∑ i ∈ Finset.range m, (step 0-step i)) := by
    conv_rhs => rw [Finset.sum_sub_distrib,hSumStep m]
    ring
  have hFirst : |f m-f 0| ≤ 2*M := by
    have h := abs_sub (f m) (f 0)
    exact h.trans ((add_le_add (hBound m le_rfl) (hBound 0 (Nat.zero_le _))).trans_eq (by ring))
  have hErr : |∑ i ∈ Finset.range m, (step 0-step i)| ≤ (m:ℝ)*((m:ℝ)*D) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (m:ℝ)*D) (fun i hi ↦ ?_)).trans_eq ?_
    · have h := Finset.mem_range.mp hi
      rw [abs_sub_comm]
      exact (hStep i h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hD)
    · simp [nsmul_eq_mul]
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm
  have hMain : (m:ℝ)*|step 0| ≤ 2*M+(m:ℝ)*((m:ℝ)*D) := by
    have h := (abs_add (f m-f 0) (∑ i ∈ Finset.range m, (step 0-step i))).trans (add_le_add hFirst hErr)
    rw [← hSum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,abs_mul,abs_of_nonneg hM.le] at h
    exact h
  change |step 0| ≤ _
  calc
    _ ≤ (2*M+(m:ℝ)*((m:ℝ)*D))/(m:ℝ) :=
      (le_div_iff₀ hM).2 (by simpa only [mul_comm |step 0|] using hMain)
    _ = _ := by field_simp [hM.ne']; ring

end FixedMass
