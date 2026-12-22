import Critical.ChartTrace

/-! A uniformly separated top partition. The first interior length
interpolates between F and the first complete lower dyadic length.
All remaining cuts are dyadic. -/
noncomputable section
namespace Critical.Cutoff
open Filter
set_option maxHeartbeats 260000

variable (i : Cutoff) {j n : ℕ}

def stopLength : ℕ → ℝ
  | 0 => i.length
  | 1 => (i.length + 2*scale i.last)/4
  | n+2 => scale (i.last-(n+1))

theorem stop_separation (hi : 1 ≤ i.length) (hn : n ≤ i.last) :
    (4/3)*i.stopLength (n+1) ≤ i.stopLength n ∧
    i.stopLength n ≤ 2*i.stopLength (n+1) := by
  obtain ⟨hl,hu⟩ := i.dyadic hi
  cases n with
  | zero =>
    simp only [stopLength]
    constructor <;> linarith
  | succ n =>
    have he : scale (i.last-n) = scale (i.last-(n+1))*2 := by
      rw [← scale_succ,show i.last-(n+1)+1 = i.last-n by omega]
    have hp := scale_pos (i.last-(n+1))
    cases n with
    | zero =>
      rw [Nat.sub_zero] at he
      simp only [stopLength]
      constructor <;> linarith
    | succ n =>
      simp only [stopLength]
      constructor <;> linarith

theorem stop_lower (hi : 1 ≤ i.length) (hj : j < i.last) (hn : n < i.last+1-j) :
    scale j ≤ i.stopLength (n+1) := by
  cases n with
  | zero =>
    have hh := scale_mono hj
    rw [scale_succ] at hh
    rw [stopLength]
    linarith only [hh,(i.dyadic hi).1,scale_pos i.last]
  | succ n =>
    rw [stopLength]
    exact scale_mono (by omega)

theorem stop_gap {β : ℝ} (hb : 0 < β) (hi : 1 ≤ i.length)
    (ht : 30/β ≤ scale j) (hj : j < i.last) (hn : n < i.last+1-j) :
    10 ≤ -β*i.stopLength (n+1) - (-β*i.stopLength n) := by
  have hc := (div_le_iff₀ hb).mp (ht.trans (i.stop_lower hi hj hn))
  have he := (i.stop_separation hi (show n ≤ i.last by omega)).1
  linarith only [hc,mul_le_mul_of_nonneg_left he hb.le]

end Critical.Cutoff
