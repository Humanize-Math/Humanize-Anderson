import PaperAlignment.SingleInterpolation

/-! Part II, §19. Transfer a positive-node L¹ comparison to the two
zero-damping axes and then to the corner. -/
noncomputable section
namespace Critical.Readout.Absolute
open PAM4D FixedMass MeasureTheory Filter Topology Finset
open scoped FixedMass
set_option maxHeartbeats 550000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {p : Data} {Z : ℕ → Ω → Operator} {a : ℝ} (q : DampedPair p μ Z a)

def Linked : Prop :=
  ∀ j ∈ range p.n, ∀ k ∈ range p.n,
    err (μ : Measure Ω) (line p (q.left (j+1)) (k+1))
      (line p (q.right (j+1)) (k+1)) ≤ q.τ

def corner (ω : Ω) : ℝ := entry p.e (q.right 0 0 ω)

theorem line_transfer (h : Linked q) (j : ℕ) (hj : j ∈ range p.n) :
    let u := interpolationCost p.n (scalarStep q.h) q.auxBound
    err (μ : Measure Ω) (line p Z (j+1))
      (line p (q.right (j+1)) 0) ≤ u + weightSum p.n * q.τ + u := by
  let l := q.left_aux j hj
  let r := q.right_aux j hj
  have hl (k) (hk : k ∈ range p.n) : Integrable (line p (q.left (j+1)) (k+1))
      (μ : Measure Ω) := integrable_line l (mem_range.mp hk)
  have hr (k) (hk : k ∈ range p.n) : Integrable (line p (q.right (j+1)) (k+1))
      (μ : Measure Ω) := integrable_line r (mem_range.mp hk)
  have h₀ : line p Z (j+1) = line p (q.left (j+1)) 0 := by
    funext x
    rw [line,line,q.left_zero]
  rw [h₀]
  exact triangle (integrable_line l (Nat.zero_le _)) (integrable_grid hr)
    (integrable_line r (Nat.zero_le _))
    (triangle (integrable_line l (Nat.zero_le _)) (integrable_grid hl)
      (integrable_grid hr) ((err_symm _ _ _).trans_le (line_error _ l))
      (compare hl hr (h j hj))) (line_error _ r)

theorem corner_transfer (h : Linked q) :
    (p.K⁻¹)^2 * err (μ : Measure Ω) (extendGrid p.n (line p Z)) (corner q) ≤ q.error := by
  let R (j) := q.right j 0
  have hl (j) (hj : j ∈ range p.n) : Integrable (line p Z (j+1)) (μ : Measure Ω) := by
    have hh := integrable_line (μ := (μ : Measure Ω)) (q.left_aux j hj) (Nat.zero_le _)
    unfold line at hh ⊢
    rw [q.left_zero] at hh
    exact hh
  have hr (j) (hj : j ∈ range p.n) : Integrable (line p R (j+1)) (μ : Measure Ω) :=
    integrable_line q.final (mem_range.mp hj)
  have hline := compare hl hr (line_transfer q h)
  exact mul_le_mul_of_nonneg_left
    (triangle (integrable_grid hl) (integrable_grid hr)
      (integrable_line q.final (Nat.zero_le _)) hline (line_error _ q.final)) (sq_nonneg _)

end Critical.Readout.Absolute
