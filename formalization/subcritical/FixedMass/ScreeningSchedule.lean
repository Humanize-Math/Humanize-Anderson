import FixedMass.ScaleBudget
import Mathlib.Algebra.Order.Floor.Ring

/-! The geometric modification schedule and the uniform bound on the
sum of the strengths of all inserted potentials. -/

open Finset
open scoped BigOperators

noncomputable section
namespace FixedMass

def screeningRadius (r₀ a : ℝ) (n : ℕ) : ℝ := r₀ * a ^ n

def screeningCount (r₀ a rFinal : ℝ) : ℕ :=
  ⌊Real.log (rFinal / r₀) / Real.log a⌋₊

theorem screeningRadius_pos {r₀ a : ℝ} (hr : 0 < r₀) (ha : 0 < a) (n : ℕ) :
    0 < screeningRadius r₀ a n := mul_pos hr (pow_pos ha _)

theorem sum_screeningRadius_succ_mul {r₀ a : ℝ} (n : ℕ) :
    (a - 1) * (∑ i ∈ Finset.range n, screeningRadius r₀ a (i + 1)) =
      a * (screeningRadius r₀ a n - r₀) := by
  induction n with
  | zero => simp [screeningRadius]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [screeningRadius, pow_succ]
    ring

theorem screeningCount_brackets {r₀ a rFinal : ℝ} (hr : 0 < r₀) (ha : 1 < a)
    (hFinal : r₀ ≤ rFinal) :
    let N := screeningCount r₀ a rFinal
    screeningRadius r₀ a N ≤ rFinal ∧ rFinal < screeningRadius r₀ a (N + 1) := by
  let u := Real.log (rFinal / r₀) / Real.log a
  let N := screeningCount r₀ a rFinal
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have haLog := Real.log_pos ha
  have hRat : 0 < rFinal / r₀ := div_pos (hr.trans_le hFinal) hr
  have hu : 0 ≤ u := div_nonneg
    (Real.log_nonneg ((le_div_iff₀ hr).2 (by simpa only [one_mul] using hFinal))) haLog.le
  have h₁ : (N : ℝ) ≤ u := Nat.floor_le hu
  have h₂ : u < (N + 1 : ℝ) := Nat.lt_floor_add_one _
  change screeningRadius r₀ a N ≤ rFinal ∧ rFinal < screeningRadius r₀ a (N + 1)
  constructor
  · have hh := (le_div_iff₀ haLog).mp h₁
    rw [← Real.log_pow] at hh
    have hpow : a ^ N ≤ rFinal / r₀ := (Real.log_le_log_iff (pow_pos ha₀ _) hRat).mp hh
    exact (mul_le_mul_of_nonneg_left hpow hr.le).trans_eq (by field_simp)
  · have h₂' : u < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast h₂
    have hh := (div_lt_iff₀ haLog).mp h₂'
    rw [← Real.log_pow] at hh
    have hpow := (Real.log_lt_log_iff hRat (pow_pos ha₀ (N + 1))).mp hh
    exact (show rFinal = r₀ * (rFinal / r₀) by field_simp).trans_lt
      (mul_lt_mul_of_pos_left hpow hr)

theorem screeningCount_le_logCost {r₀ a rFinal L : ℝ} (hr : 0 < r₀) (ha : 1 < a)
    (hFinal : r₀ ≤ rFinal) (hTime : Real.log (rFinal / r₀) ≤ L) :
    (screeningCount r₀ a rFinal : ℝ) ≤ L / Real.log a := by
  have h : 0 ≤ Real.log (rFinal / r₀) / Real.log a := div_nonneg
    (Real.log_nonneg ((le_div_iff₀ hr).2 (by simpa only [one_mul] using hFinal))) (Real.log_pos ha).le
  exact (Nat.floor_le h).trans (div_le_div_of_nonneg_right hTime (Real.log_pos ha).le)

/-- Sum a deterministic upper envelope for the positive screen
increments. The constant depends only on the ratio of adjacent scales. -/
theorem screeningPotential_total_le {r₀ a : ℝ} (hr : 0 < r₀) (ha : 1 < a)
    (N : ℕ) (u : ℕ → ℝ)
    (hu : ∀ n ∈ Finset.range N, u n ≤ 2 * (screeningRadius r₀ a n)⁻¹ ^ 2) :
    ∑ n ∈ Finset.range N, u n ≤
      2 * r₀⁻¹ ^ 2 * (1 - (a⁻¹ ^ 2))⁻¹ := by
  let q := a⁻¹ ^ 2
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have haInv : a⁻¹ < 1 := (inv_lt_one₀ ha₀).mpr ha
  have hq : q < 1 := by
    dsimp [q]
    nlinarith only [mul_pos (sub_pos.mpr haInv) (show 0 < 1 + a⁻¹ by positivity)]
  have hSummable := summable_geometric_of_lt_one (show 0 ≤ q by dsimp [q]; positivity) hq
  calc
    _ ≤ ∑ n ∈ Finset.range N, 2 * (screeningRadius r₀ a n)⁻¹ ^ 2 := Finset.sum_le_sum hu
    _ = (2 * r₀⁻¹ ^ 2) * ∑ n ∈ Finset.range N, q ^ n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [q]
      rw [screeningRadius, mul_inv_rev, mul_pow, ← inv_pow, ← pow_mul (a⁻¹) n 2,
        ← pow_mul (a⁻¹) 2 n, mul_comm n 2]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← tsum_geometric_of_lt_one (show 0 ≤ q by dsimp [q]; positivity) hq]
      exact hSummable.sum_le_tsum _ (fun n _ ↦ pow_nonneg (sq_nonneg _) _)

end FixedMass
