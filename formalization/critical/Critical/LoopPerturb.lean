import Critical.LoopCurvature

/-! The two slopes can be compared from the two-sided form
estimate alone. This avoids any symmetry assumption on Q. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}

structure Near (η x A B y a b : ℝ) : Prop where
  scale : 0 ≤ η
  small : η ≤ 1/8
  free : ∀ u, 0 ≤ poly y a b u
  dir : 0 ≤ b
  quadratic : |B-b| ≤ 4*η*b
  perturb : ∀ u, |poly x A B u - poly y a b u| ≤ 4*η*poly y a b u

namespace Near
variable (h : Near η x A B y a b)
include h

theorem origin : 0 ≤ y ∧ |x-y| ≤ 4*η*y := by
  simpa [poly] using And.intro (h.free 0) (h.perturb 0)

theorem positive (u : ℝ) : 0 ≤ poly x A B u := by
  linarith only [h.free u,(abs_le.mp (h.perturb u)).1,
    mul_le_mul_of_nonneg_right h.small (h.free u)]

theorem axes : 0 ≤ B ∧ B ≤ 2*b ∧ x ≤ 2*y := by
  have he := mul_le_mul_of_nonneg_right h.small h.dir
  have hx := mul_le_mul_of_nonneg_right h.small h.origin.1
  refine ⟨?_,?_,?_⟩ <;> linarith only [abs_le.mp h.quadratic,abs_le.mp h.origin.2,
    h.origin.1,h.dir,he,hx]

theorem cross : (A-a)^2 ≤ 64*η^2*b*y := by
  have hd : (A-a)^2 ≤ 4*(4*η*b)*(4*η*y) := by
    refine discriminant ?_
    intro u
    have hu := (abs_le.mp (h.perturb u)).1
    have hv := (abs_le.mp (h.perturb (-u))).2
    unfold poly at hu hv
    linarith only [hu,hv]
  exact hd.trans_eq (by ring)

theorem square : |A^2-a^2| ≤ 64*η*b*y := by
  have h₁ := discriminant (x := y) (A := a) (B := b) h.free
  have h₂ := discriminant (x := x) (A := A) (B := B) h.positive
  have hp := h.origin.1
  have hd := h.dir
  have hs := h.scale
  have hu : (A+a)^2 ≤ 64*b*y := by
    have hx : 0 ≤ x := by simpa [poly] using h.positive 0
    have hh := mul_le_mul h.axes.2.1 h.axes.2.2 hx (by positivity)
    linarith only [h₁,h₂,hh,sq_nonneg (A-a),mul_nonneg hd hp]
  rw [sq_sub_sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (mul_le_mul hu h.cross (sq_nonneg _) (by positivity)).trans_eq (by ring)

end Near
end Critical.TwoLoop.Return.Difference
