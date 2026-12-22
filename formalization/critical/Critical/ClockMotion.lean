import Critical.Secant
import Critical.ChartEntries

/-!
§10. One finite partition for the kinetic coordinates and the
reciprocal coupling. On each subinterval hold the anchor fixed,
switch schemes once, then vary the measurement to the next anchor.
All three motions are measured before summing over the partition.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open Lifts Modes
set_option maxHeartbeats 420000

def fieldCost (K N c : ℝ) := K*Real.exp (-c*N)
def moveCost (K N δ : ℝ) := K*N^(-(2*δ))/N
def sensitivity (K N δ d : ℝ) := K*N^δ/d

/-- The anchor displacement on a subinterval is the change in the
physical matrix. Lengths are allowed to vanish at the endpoints. -/
structure Partition (K N δ c : ℝ) where
  n : ℕ
  θ : ℕ → ℝ
  length : (∑ j ∈ Finset.range n, θ j) ≤ 4*N
  count : (n : ℝ) ≤ K*N^5
  nonneg : ∀ j < n, 0 ≤ θ j
  anchor : ℕ → MatrixData
  speed : ∀ j < n, ∃ f : ℝ → MatrixData, f 0 = anchor j ∧
    f 1 = anchor (j+1) ∧ Secant.Piece f 0 (θ j * moveCost K N δ)
  rate : 0 < c

namespace Partition
variable {K N δ c d : ℝ} (p : Partition K N δ c)

def Track (x y d : ℝ) : Prop :=
  ∃ z : ℕ → ℝ, z 0 = x ∧ z p.n = y ∧
    ∀ j < p.n, ∃ f g : ℝ → ℝ, f 0 = z j ∧ g 1 = z (j+1) ∧
      Secant.Piece f 0 (p.θ j * fieldCost K N c) ∧
      |g 0 - f 1| ≤ fieldCost K N c ∧
      Secant.Piece g 0 (sensitivity K N δ d * ‖p.anchor (j+1) - p.anchor j‖)

theorem shift (j : ℕ) (hj : j < p.n) :
    ‖p.anchor (j+1) - p.anchor j‖ ≤ p.θ j * moveCost K N δ := by
  obtain ⟨f,h₀,h₁,hf⟩ := p.speed j hj
  simpa only [sub_zero,h₀,h₁] using hf.bound

variable {p} {x y : ℝ}

theorem Track.total (h : p.Track x y d) (hK : 0 < K) (hN : 0 < N) (hd : 0 < d) :
    |x-y| ≤ K*N^5 * fieldCost K N c +
      4*N * (fieldCost K N c + sensitivity K N δ d * moveCost K N δ) := by
  let A := fieldCost K N c
  let B := sensitivity K N δ d
  let V := moveCost K N δ
  have ha : 0 ≤ A := by unfold A fieldCost; positivity
  have hb : 0 ≤ B := by unfold B sensitivity; positivity
  have hv : 0 ≤ V := by unfold V moveCost; positivity
  obtain ⟨z,hx,hy,hz⟩ := h
  have hs (j : ℕ) (hj : j ∈ Finset.range p.n) :
      |z (j+1)-z j| ≤ A + p.θ j * (A+B*V) := by
    obtain ⟨f,g,hf,hg,hw,hh,hm⟩ := hz j (Finset.mem_range.mp hj)
    have h₁ := hw.bound
    have h₂ := hm.bound
    rw [sub_zero,Real.norm_eq_abs,hf] at h₁
    rw [sub_zero,Real.norm_eq_abs,hg] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (p.shift j (Finset.mem_range.mp hj)) hb)
    change |g 0-f 1| ≤ A at hh
    change |f 1-z j| ≤ p.θ j*A at h₁
    change |z (j+1)-g 0| ≤ B*(p.θ j*V) at h₃
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp hh,abs_le.mp h₃]
  rw [← hx,← hy,abs_sub_comm,← Finset.sum_range_sub z]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hs).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right p.count ha)
    (mul_le_mul_of_nonneg_right p.length (show 0 ≤ A+B*V by positivity))

/-- The two readings use the same path. For matrix entries the
sensitivity to moving the measurement has one more inverse power of N. -/
def Readings (p : Partition K N δ c) (G H : KineticMatrix) (x y : ℝ) : Prop :=
  p.Track x y 1 ∧ ∃ U V : KineticMatrix, ∀ i j, i ≤ j →
    |U i j-G i j| ≤ K/N ∧ |V i j-H i j| ≤ K/N ∧ p.Track (U i j) (V i j) N

end Partition
end Critical.Trajectory.Chart
