import Critical.AlarmMassArc

/-! Division by the running variance is justified by the same L¹
error that controls the clock. Each insertion is paid once, between
the incoming and outgoing endpoints at its own logarithmic time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Finset Set MeasureTheory

set_option maxHeartbeats 600000

structure Run (A q : ℝ) where
  n : ℕ
  time : ℕ → ℝ
  B : ℕ → ℝ → ℝ
  E : ℕ → ℝ → ℝ
  smooth : ∀ i < n, Arc A (time i) (time (i+1)) (B i) (E i)

namespace Run

variable {A q : ℝ} (r : Run A q)

def start (i : ℕ) := r.B i (r.time i)
def stop (i : ℕ) := r.B i (r.time (i+1))
def jump (i : ℕ) := |r.start (i+1) - r.stop i|
def error (i : ℕ) := ∫ t in r.time i..r.time (i+1), |r.E i t|
def spent (k : ℕ) := |r.start 0 - q| + ∑ i ∈ range k, (r.error i + r.jump i)
def total := r.spent r.n

theorem err_pos (i : ℕ) (hi : i < r.n) : 0 ≤ r.error i :=
  intervalIntegral.integral_nonneg (r.smooth i hi).ordered (fun _ _ => abs_nonneg _)

theorem spent_step (i : ℕ) :
    r.spent (i+1) = r.spent i + (r.error i + r.jump i) := by
  rw [spent,spent,sum_range_succ,← add_assoc]

theorem spent_le (i : ℕ) (hi : i ≤ r.n) : r.spent i ≤ r.total := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih =>
    rw [r.spent_step] at ih
    exact (le_add_of_nonneg_right (add_nonneg (r.err_pos j hj) (abs_nonneg _))).trans ih

theorem initial : |r.start 0-q| ≤ r.total := by
  simpa only [spent,range_zero,sum_empty,add_zero] using r.spent_le 0 (Nat.zero_le _)

theorem nonneg : 0 ≤ r.total := (abs_nonneg _).trans r.initial

theorem lower (hA : 0 < A) (i : ℕ) (hi : i ≤ r.n) :
    q - r.spent i ≤ r.start i := by
  induction i with
  | zero =>
    simp only [spent,range_zero,sum_empty,add_zero]
    linarith only [neg_le_abs (r.start 0 - q)]
  | succ i ih =>
    rw [r.spent_step]
    have he : r.start i - r.stop i ≤ r.error i :=
      (r.smooth i hi).lower hA (right_mem_Icc.mpr (r.smooth i hi).ordered)
    have hu : -(r.start (i+1) - r.stop i) ≤ r.jump i := neg_le_abs _
    linarith only [ih (Nat.le_of_succ_le hi),he,hu]

theorem clock (hA : 0 < A) {c : ℝ} (hc : 0 < c) (hu : c+r.total ≤ q)
    (i : ℕ) (hi : i ≤ r.n) :
    |A/r.start i + r.time i - (A/q + r.time 0)| ≤ A/c^2 * r.spent i := by
  have hb (j : ℕ) (hj : j ≤ r.n) : c ≤ r.start j := by
    linarith only [hu,r.lower hA j hj,r.spent_le j hj]
  induction i with
  | zero =>
    rw [add_sub_add_right_eq_sub]
    simpa only [spent,range_zero,sum_empty,add_zero] using clock_jump hA hc
      (le_trans (le_add_of_nonneg_right r.nonneg) hu) (hb 0 hi)
  | succ i ih =>
    have hl := r.spent_le (i+1) hi
    rw [r.spent_step] at hl
    have hh := Nat.le_of_succ_le hi
    have hj : 0 ≤ r.jump i := abs_nonneg _
    have hs : c + r.error i ≤ r.start i := by
      linarith only [hl,hj,r.lower hA i hh,hu]
    have he : r.start i - r.stop i ≤ r.error i :=
      (r.smooth i hi).lower hA (right_mem_Icc.mpr (r.smooth i hi).ordered)
    have ha : |A/r.stop i + r.time (i+1) - (A/r.start i + r.time i)| ≤
        A/c^2 * r.error i := (r.smooth i hi).clock hA hc hs
    have hk : |A/r.start (i+1) - A/r.stop i| ≤ A/c^2 * r.jump i :=
      clock_jump hA hc (by linarith only [he,hs]) (hb (i+1) hi)
    rw [r.spent_step]
    obtain ⟨hl₁,hl₂⟩ := abs_le.mp (ih hh)
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
    obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
    exact abs_le.mpr ⟨by linarith only [hl₁,ha₁,hk₁],by linarith only [hl₂,ha₂,hk₂]⟩

theorem estimate (hA : 0 < A) (hq : 0 < q) (hu : r.total ≤ q/2) :
    |A/r.start r.n + r.time r.n - (A/q + r.time 0)| ≤ A/(q/2)^2 * r.total :=
  r.clock hA (half_pos hq) (by linarith only [hu]) _ le_rfl

end Run
end Critical.Shield.Alarm.Mass
