import FixedMass.PhysicalNonlinearGeometricTimes
import FixedMass.PhysicalNonlinearPointFTC

/-! Splitting the physical clock at (R/sqrt{2}) keeps the residual
heat positive on the early side and gives comparable radii on the late side. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

def physicalNonlinearPointSplitTime (u : ℝ) : ℝ := u-Real.log 2/2

theorem physicalNonlinearPointSplitTime_lt (u : ℝ) : physicalNonlinearPointSplitTime u < u :=
  sub_lt_self _ (half_pos (Real.log_pos (by norm_num)))

theorem cutoffTime_physicalNonlinearPointSplit (r₀ u : ℝ) :
    cutoffTime r₀ (physicalNonlinearPointSplitTime u) = cutoffTime r₀ u/2 := by
  have h : 2*physicalNonlinearPointSplitTime u = 2*u-Real.log 2 := by dsimp only [physicalNonlinearPointSplitTime]; ring
  rw [cutoffTime,cutoffTime,h,Real.exp_sub,Real.exp_log (by norm_num)]
  ring

theorem physicalNonlinearPoint_early_heat {r₀ α u v : ℝ}
    (hα : 0 < α) (hv : v ≤ physicalNonlinearPointSplitTime u) :
    α*cutoffTime r₀ v ≤ α*cutoffTime r₀ u/2 := by
  have h : cutoffTime r₀ v ≤ cutoffTime r₀ (physicalNonlinearPointSplitTime u) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv (by norm_num))) (sq_nonneg _)
  rw [cutoffTime_physicalNonlinearPointSplit] at h
  exact (mul_le_mul_of_nonneg_left h hα.le).trans_eq (by ring)

theorem physicalNonlinearPoint_late_radius {r₀ u v : ℝ} (hr₀ : 0 < r₀)
    (hv : v ∈ Icc (physicalNonlinearPointSplitTime u) u) :
    (r₀*Real.exp u)/2 ≤ r₀*Real.exp v ∧ r₀*Real.exp v ≤ r₀*Real.exp u := by
  have h₀ : 0 < r₀*Real.exp u := mul_pos hr₀ (Real.exp_pos _)
  have hv₀ : 0 < r₀*Real.exp v := mul_pos hr₀ (Real.exp_pos _)
  refine ⟨?_,mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hr₀.le⟩
  have hSq : (r₀*Real.exp u)^2/2 ≤ (r₀*Real.exp v)^2 := by
    rw [← cutoffTime_eq_logRadius_sq,← cutoffTime_eq_logRadius_sq,← cutoffTime_physicalNonlinearPointSplit]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.1 (by norm_num))) (sq_nonneg _)
  have hSq' : ((r₀*Real.exp u)/2)^2 ≤ (r₀*Real.exp v)^2 := by nlinarith only [hSq,sq_nonneg (r₀*Real.exp u)]
  exact (sq_le_sq₀ (by positivity) hv₀.le).mp hSq'

set_option maxHeartbeats 850000 in
theorem exists_physicalNonlinearPoint_split_index {A u : ℝ} (hA : 1 < A) {n : ℕ}
    (hu₀ : 0 ≤ physicalNonlinearPointSplitTime u) (hn : (n:ℝ)*Real.log A ≤ u) :
    ∃ k ≤ n,
      (∀ j ≤ k, (j:ℝ)*Real.log A ≤ physicalNonlinearPointSplitTime u) ∧
      (∀ j, k < j → j ≤ n → physicalNonlinearPointSplitTime u < (j:ℝ)*Real.log A) ∧
      (∀ j, k ≤ j → j < n →
        (j+1:ℕ)*Real.log A - max (physicalNonlinearPointSplitTime u) ((j:ℝ)*Real.log A) ≤ Real.log A) ∧
      (∀ j, k ≤ j → j ≤ n →
        max (physicalNonlinearPointSplitTime u) ((j:ℝ)*Real.log A) ∈
          Icc (physicalNonlinearPointSplitTime u) u) := by
  let t := physicalNonlinearPointSplitTime u
  let d := Real.log A
  have hd : 0 < d := Real.log_pos hA
  let k := min n ⌊t/d⌋₊
  have htd : 0 ≤ t/d := div_nonneg hu₀ hd.le
  have hFloor : (⌊t/d⌋₊:ℝ) ≤ t/d := Nat.floor_le htd
  refine ⟨k,min_le_left _ _,?_,?_,?_,?_⟩
  · intro j hj
    have hCast : (j:ℝ) ≤ (⌊t/d⌋₊:ℝ) := by exact_mod_cast hj.trans (min_le_right n ⌊t/d⌋₊)
    exact (le_div_iff₀ hd).mp (hCast.trans hFloor)
  · intro j hj hjn
    have hk : ¬ n ≤ ⌊t/d⌋₊ := by
      intro hn'
      have h := min_eq_left hn'
      change min n ⌊t/d⌋₊ < j at hj
      rw [h] at hj
      exact (not_lt_of_ge hjn) hj
    have hj' : ⌊t/d⌋₊+1 ≤ j := by
      change min n ⌊t/d⌋₊ < j at hj
      rw [min_eq_right (le_of_not_ge hk)] at hj
      exact hj
    have hCast : (↑⌊t/d⌋₊:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hj'
    exact (div_lt_iff₀ hd).mp ((Nat.lt_floor_add_one (t/d)).trans_le hCast)
  · intro j _ _
    push_cast
    have h := le_max_right t ((j:ℝ)*d)
    change (j+1)*d-max t ((j:ℝ)*d) ≤ d
    linarith only [h]
  · intro j _ hj
    have hCast : (j:ℝ) ≤ (n:ℝ) := by exact_mod_cast hj
    exact ⟨le_max_left _ _,max_le (physicalNonlinearPointSplitTime_lt u).le
      ((mul_le_mul_of_nonneg_right hCast hd.le).trans hn)⟩

end FixedMass
