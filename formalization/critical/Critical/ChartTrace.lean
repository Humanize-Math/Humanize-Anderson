import Critical.RecordChart
import Critical.StripLifts

/-!
# The clock and kinetic trace of one physical chart

Use the stored matrix and bare coupling at each complete dyadic index.
The last index is the physical cutoff itself with kinetic matrix I.
Consequently the adjusted clock at that index uses the true length L,
even when L is strictly between two consecutive dyadic lengths.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass Modes Lifts
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

def clockAt (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :=
  if j < i.last then Record.Box.clock j (q.record i x j) else i.y

def kineticAt (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) : MatrixData :=
  if j < i.last then Record.Box.coordinates (q.record i x j) else 0

def lengthAt (i : Cutoff) (j : ℕ) := if j < i.last then scale j else i.length

def adjusted (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :=
  couplingClock (q.clockAt i x j) - lengthAt i j

variable {q : Chart} {i : Cutoff} {x C η : ℝ} {j : ℕ}

/-- A nonempty suffix guarantees that the physical length is large
enough for the natural-number dyadic index to have its usual meaning. -/
theorem dyadic_of_lt (hj : j < i.last) :
    scale i.last ≤ i.length ∧ i.length < 2*scale i.last := by
  apply i.dyadic
  apply Nat.floor_pos.mp
  by_contra! hh
  have hz : ⌊i.length⌋₊ = 0 := Nat.eq_zero_of_le_zero hh
  simp [Cutoff.last,hz] at hj

/-- At the final step the next length can be greater than twice the
present length, and is always strictly less than four times it. -/
theorem lengthAt_succ (hj : j < i.last) :
    scale j * 2 ≤ lengthAt i (j+1) ∧ lengthAt i (j+1) < 4*scale j := by
  have hp := scale_pos j
  by_cases hh : j+1 < i.last
  · rw [lengthAt,if_pos hh,scale_succ]
    exact ⟨le_rfl,by linarith only [hp]⟩
  have he : i.last = j+1 := by omega
  have hb := dyadic_of_lt hj
  rw [he,scale_succ] at hb
  rw [lengthAt,if_neg hh]
  exact ⟨hb.1,by linarith only [hb.2]⟩

/-- Adjacent observations on the actual records, including the last
partial interval. The matrix cost is charged at the larger length. -/
structure Leg (q : Chart) (C η : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop where
  inside : j < i.last
  large : 2 ≤ q.clockAt i x j
  clock : ∀ l, j ≤ l → l < i.last →
    ClockRecord (q.adjusted i x l) (q.adjusted i x (l+1)) (C * scale l ^ (-η))
  matrix : ∀ l, j ≤ l → l < i.last →
    MatrixRecord (q.kineticAt i x l) (q.kineticAt i x (l+1)) (C / lengthAt i (l+1))

private theorem matrix_gain {G H : MatrixData} (hj : j < i.last)
    (h : MatrixRecord G H (C / lengthAt i (j+1))) :
    MatrixRecord G H (C / scale j / 2) := by
  have hl := (lengthAt_succ hj).1
  have hp := mul_pos (scale_pos j) (by norm_num : (0:ℝ) < 2)
  have hc : 0 ≤ C := by
    have hh := (norm_nonneg _).trans h.bound
    rw [le_div_iff₀ (hp.trans_le hl),zero_mul] at hh
    exact hh
  have he : C / lengthAt i (j+1) / 3 ≤ C / scale j / 2 / 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (div_le_div_of_nonneg_left hc hp hl).trans_eq (by ring)
  obtain ⟨U,V,h₁,h₂,h₃⟩ := h
  exact ⟨U,V,h₁.trans he,h₂.trans he,h₃.trans he⟩

theorem Leg.trace (h : Leg q C η i x j) :
    Trace C η i.length i.y j (Record.Box.clock j (q.record i x j))
      (Record.Box.coordinates (q.record i x j)) := by
  have hj := h.inside
  refine ⟨by simpa only [clockAt,if_pos hj] using h.large,
    (scale_mono hj.le).trans (dyadic_of_lt hj).1,
    i.last,hj.le,q.adjusted i x,q.kineticAt i x,?_,?_,?_,?_,?_⟩
  · simp only [adjusted,clockAt,lengthAt,if_pos hj]
  · simp [adjusted,clockAt,lengthAt]
  · exact if_pos hj
  · intro l hl
    exact if_neg (not_lt.mpr hl)
  · intro l hl hu
    exact ⟨h.clock l hl hu,matrix_gain hu (h.matrix l hl hu)⟩

/-- The bare parameters for each endpoint of an adjacent comparison. -/
def cutoffAt (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) : Cutoff :=
  if j < i.last then (q.record i x j).cutoff j else i

def matrixAt (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) : KineticMatrix :=
  if j < i.last then (q.record i x j).matrix else 1

def varianceAt (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :=
  (q.cutoffAt i x j).variance

def coefficientAt (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :=
  (2*Real.pi^2 * Real.sqrt (q.matrixAt i x j).det)⁻¹

theorem lengthAt_eq (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :
    (q.cutoffAt i x j).length = lengthAt i j := by
  by_cases h : j < i.last <;> simp [cutoffAt,lengthAt,h,Record.Box.length]

theorem clockAt_eq (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :
    1/(q.coefficientAt i x j * q.varianceAt i x j) = q.clockAt i x j := by
  rw [coefficientAt,varianceAt,Cutoff.variance,one_div,mul_inv,inv_inv,← inv_pow]
  by_cases h : j < i.last
  · simp only [matrixAt,cutoffAt,clockAt,if_pos h]
    exact ((q.record i x j).clock_formula j q.L q.hL).symm
  · simp only [matrixAt,cutoffAt,clockAt,if_neg h,Matrix.det_one,Real.sqrt_one,mul_one]
    exact i.reciprocal.symm

/-- The lower endpoint of the two-loop calculation uses the physical
variance, determinant and logarithmic length of the chosen record. -/
structure Anchored (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ)
    (p : TwoLoop.Endpoint) : Prop where
  length : p.L = (q.cutoffAt i x j).length
  coefficient : p.D = q.coefficientAt i x j
  variance : p.q = q.varianceAt i x j

theorem Anchored.physical {p : TwoLoop.Endpoint} (h : Anchored q i x j p) :
    p.physical = q.adjusted i x j := by
  rw [TwoLoop.Endpoint.physical,h.length,h.coefficient,h.variance,
    clockAt_eq,lengthAt_eq,adjusted]

/-- At the common observation radius compare the reciprocal variables
before applying the logarithmic clock correction. -/
def ClockStep (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) (B : ℝ) : Prop :=
  ∃ p r : TwoLoop.Endpoint, q.Anchored i x j p ∧ q.Anchored i x (j+1) r ∧
    p.run.time p.run.n = r.run.time r.run.n ∧ p.penalty ≤ B/4 ∧ r.penalty ≤ B/4 ∧
    |p.run.value p.run.n - r.run.value r.run.n| ≤ B/4 ∧ |p.A/p.D - r.A/r.D| ≤ B/4

theorem ClockStep.record {B : ℝ} (h : ClockStep q i x j B) :
    ClockRecord (q.adjusted i x j) (q.adjusted i x (j+1)) B := by
  obtain ⟨p,r,hp,hr,ht,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨p,r,ht,?_,?_,?_,?_⟩
  · simpa only [hp.physical,sub_self,abs_zero,add_zero] using h₁
  · simpa only [hr.physical,sub_self,abs_zero,add_zero] using h₂
  · exact (TwoLoop.clock_lipschitz (p.run.large _ le_rfl) (r.run.large _ le_rfl)).trans h₃
  · rw [TwoLoop.Endpoint.finite,TwoLoop.Endpoint.finite,TwoLoop.finitePart,TwoLoop.finitePart,
      sub_sub_sub_cancel_left,abs_sub_comm]
    exact h₄

end Critical.Trajectory.Chart
