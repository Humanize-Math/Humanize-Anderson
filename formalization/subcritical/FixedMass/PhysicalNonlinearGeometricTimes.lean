import FixedMass.PhysicalNonlinearPathGap
import FixedMass.PhysicalNonlinearScheduleGeometry
import Mathlib.Data.Fin.Rev

/-! Logarithmic times and a reverse geometric index for a suffix of the
actual geometric screening schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

theorem screeningRadius_suffix_reverse {ℓ n : ℕ} (r₀ : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (i : Fin n) :
    screeningRadius r₀ a (ℓ+i.val+1)/r =
      (screeningRadius r₀ a (ℓ+n)/r)*Real.exp (-Real.log a*((Fin.rev i).val:ℝ)) := by
  have hIndex : ℓ+n = ℓ+i.val+1+(Fin.rev i).val := by
    change ℓ+n = ℓ+i.val+1+(n-(i.val+1))
    have hi := i.isLt
    omega
  have hE : Real.exp (-Real.log a*((Fin.rev i).val:ℝ)) = (a^(Fin.rev i).val)⁻¹ := by
    rw [neg_mul,Real.exp_neg,← Real.rpow_def_of_pos ha,Real.rpow_natCast]
  rw [hE, hIndex, screeningRadius, screeningRadius, pow_add]
  field_simp [hr.ne',ne_of_gt ha] <;> ring

def physicalScreeningSuffixLogTimes {ℓ n : ℕ} (a start : ℝ) (i : Fin (n+1)) : ℝ :=
  if i.val = 0 then start else ((ℓ+i.val:ℕ):ℝ)*Real.log a

@[simp] theorem physicalScreeningSuffixLogTimes_zero {ℓ n : ℕ} (a start : ℝ) :
    physicalScreeningSuffixLogTimes (ℓ := ℓ) (n := n) a start 0 = start := by
  simp [physicalScreeningSuffixLogTimes]

theorem physicalScreeningSuffixLogTimes_succ {ℓ n : ℕ} (a start : ℝ) (i : Fin n) :
    physicalScreeningSuffixLogTimes (ℓ := ℓ) (n := n) a start i.succ =
      ((ℓ+i.val+1:ℕ):ℝ)*Real.log a := by
  unfold physicalScreeningSuffixLogTimes
  rw [if_neg (show i.succ.val ≠ 0 from Nat.succ_ne_zero i.val)]
  change ((ℓ+(i.val+1):ℕ):ℝ)*Real.log a = _
  rw [← Nat.add_assoc]

theorem physicalScreeningSuffixLogTimes_monotone {ℓ n : ℕ} {a start : ℝ} (ha : 1 ≤ a)
    (hStart : start ≤ ((ℓ+1:ℕ):ℝ)*Real.log a) :
    Monotone (physicalScreeningSuffixLogTimes (ℓ := ℓ) (n := n) a start) := by
  intro i j hij
  unfold physicalScreeningSuffixLogTimes
  by_cases hj : j.val = 0
  · have hi : i.val = 0 := by have hi' : i.val ≤ j.val := hij; omega
    rw [if_pos hi,if_pos hj]
  · rw [if_neg hj]
    by_cases hi : i.val = 0
    · have hJ : ℓ+1 ≤ ℓ+j.val := Nat.add_le_add_left (Nat.pos_of_ne_zero hj) _
      rw [if_pos hi]
      exact hStart.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (Real.log_nonneg ha))
    · rw [if_neg hi]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hij ℓ) (Real.log_nonneg ha)

theorem physicalScreeningSuffixLogTimes_step_length_le {ℓ n : ℕ} {a start : ℝ}
    (hStart : (ℓ:ℝ)*Real.log a ≤ start) (i : Fin n) :
    physicalScreeningSuffixLogTimes (ℓ := ℓ) (n := n) a start i.succ -
      physicalScreeningSuffixLogTimes (ℓ := ℓ) (n := n) a start i.castSucc ≤ Real.log a := by
  rw [physicalScreeningSuffixLogTimes_succ]
  change ((ℓ+i.val+1:ℕ):ℝ)*Real.log a -
    (if i.val = 0 then start else ((ℓ+i.val:ℕ):ℝ)*Real.log a) ≤ Real.log a
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    simp only [hi,Nat.add_zero,Nat.cast_add,Nat.cast_one]
    linarith only [hStart]
  · rw [if_neg hi]
    simp only [Nat.cast_add,Nat.cast_one]
    ring_nf
    rfl

theorem physicalScreeningSuffixLogTimes_cutoffTime {ℓ n : ℕ} (r₀ : ℝ) {a start : ℝ}
    (ha : 0 < a) (i : Fin n) :
    cutoffTime r₀ (physicalScreeningSuffixLogTimes (ℓ := ℓ) (n := n) a start i.succ) =
      screeningRadius r₀ a (ℓ+i.val+1)^2 := by
  rw [physicalScreeningSuffixLogTimes_succ,cutoffTime_eq_logRadius_sq,screeningRadius_log_time r₀ ha]

end FixedMass
