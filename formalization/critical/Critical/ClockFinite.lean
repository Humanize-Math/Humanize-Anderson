import Critical.ChartEntries
import Mathlib.Analysis.Calculus.MeanValue

/-! Section 9. The finite part is evaluated at the same ten kinetic
coordinates as the recorded matrix step. A bound on its derivative in
the maximum norm therefore costs no additional dimension factor. -/
noncomputable section
namespace Critical.Trajectory.Chart
open Modes Lifts
set_option maxHeartbeats 320000

def finiteCube := Metric.closedBall (0 : MatrixData) (1/8)

theorem entries_mem_of_cube {G : KineticMatrix} (h : matrixCube G (1/8)) :
    entries G ∈ finiteCube := by
  rw [finiteCube,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonempty]
  intro k
  rw [entries,Real.norm_eq_abs]
  exact h _ _

theorem entries_mem_cube (z : Record.Box) : entries z.matrix ∈ finiteCube :=
  entries_mem_of_cube z.cube

theorem entries_one_mem_cube : entries 1 ∈ finiteCube := by
  apply entries_mem_of_cube
  intro i j
  rw [sub_self,abs_zero]
  norm_num

theorem entries_matrixAt_mem_cube (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :
    entries (q.matrixAt i x j) ∈ finiteCube := by
  unfold matrixAt
  split
  · exact entries_mem_cube _
  · exact entries_one_mem_cube

/-- The measured ratios A/D are values of a common differentiable
function on the closed cube, including its boundary. -/
def FiniteTest (G H : KineticMatrix) (p r : TwoLoop.Endpoint) (K : ℝ) : Prop :=
  ∃ F : MatrixData → ℝ, DifferentiableOn ℝ F finiteCube ∧
    (∀ x ∈ finiteCube, ‖fderivWithin ℝ F finiteCube x‖ ≤ K) ∧
    F (entries G) = p.A/p.D ∧ F (entries H) = r.A/r.D

variable {G H : KineticMatrix} {p r : TwoLoop.Endpoint} {K N L δ : ℝ}

theorem FiniteTest.bound (hf : FiniteTest G H p r K) (hm : MatrixStep G H (K / L))
    (hK : 1 ≤ K) (hN : 1 ≤ N) (hL : N ≤ L) (hs : K ≤ Real.sqrt N)
    (hδ : δ ≤ 1/2) (hG : entries G ∈ finiteCube) (hH : entries H ∈ finiteCube) :
    |p.A/p.D-r.A/r.D| ≤ K * N ^ (-δ) := by
  obtain ⟨F,hd,hf,hp,hr⟩ := hf
  have hc : Convex ℝ finiteCube := convex_closedBall _ _
  have h := hc.norm_image_sub_le_of_norm_fderivWithin_le hd hf hH hG
  rw [hp,hr,Real.norm_eq_abs] at h
  have hn := zero_lt_one.trans_le hN
  refine h.trans (mul_le_mul_of_nonneg_left (hm.record.bound.trans ?_) (zero_le_one.trans hK))
  calc
    K / L ≤ Real.sqrt N / L := div_le_div_of_nonneg_right hs (hn.le.trans hL)
    _ ≤ Real.sqrt N / N := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hn hL
    _ = N ^ (1/2 - 1 : ℝ) := by rw [Real.sqrt_eq_rpow,Real.rpow_sub_one hn.ne']
    _ ≤ N ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ])

end Critical.Trajectory.Chart

