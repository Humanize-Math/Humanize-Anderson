import Critical.StripChain

/-! Control of the distance from the current anchor and of the
total variation of the anchors. Only the projected speed is used. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

namespace StripChain
variable [CompleteSpace E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : StripChain E a b) (π : E →L[ℝ] G) (x : E) {j : ℕ} {V : ℝ}

def Speed (V : ℝ) : Prop :=
  ∀ j < p.n, ∀ t ∈ p.arc j, ‖π ((p.field j).v t (p.piece x j t,p.node x j))‖ ≤ V

theorem anchor (hv : p.Speed π x V) (hj : j < p.n) (ht : t ∈ p.arc j) :
    dist (π (p.piece x j t)) (π (p.node x j)) ≤ V * (t-p.time j) := by
  let f (s : ℝ) := π (p.piece x j s)
  have he (s) (hs : s ∈ p.arc j) :
      HasDerivAt f (π ((p.field j).v s (p.piece x j s,p.node x j))) s :=
    π.hasFDerivAt.comp_hasDerivAt s (p.solves x hs)
  have hd : ∀ t ∈ p.arc j, DifferentiableAt ℝ f t := fun s hs => (he s hs).differentiableAt
  have hb : ∀ t ∈ p.arc j, ‖deriv f t‖ ≤ V := by
    intro s hs
    rw [(he s hs).deriv]
    exact hv j hj s hs
  have hh := (convex_Icc (p.time j) (p.time (j+1))).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.mpr (p.le j)) ht
  dsimp only [f] at hh
  rw [p.left,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  rwa [dist_eq_norm]

theorem total (hv : p.Speed π x V) (hj : j ≤ p.n) :
    (∑ i ∈ Finset.range j, dist (π (p.node x (i+1))) (π (p.node x i))) ≤ V*(p.time j-a) := by
  induction j with
  | zero => simp [p.start]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hh := p.anchor π x hv hj (right_mem_Icc.mpr (p.le j))
    rw [p.right] at hh
    exact (add_le_add (ih (Nat.le_of_succ_le hj)) hh).trans_eq (by ring)

theorem displacement (hv : p.Speed π x V) :
    dist (π (p.node x p.n)) (π x) ≤ V*(b-a) := by
  have hh := dist_le_range_sum_dist (fun i => π (p.node x i)) p.n
  have hu := p.total π x hv le_rfl
  rw [p.stop] at hu
  rw [dist_comm]
  apply hh.trans
  simpa only [dist_comm] using hu

end StripChain
end Critical.Trajectory
