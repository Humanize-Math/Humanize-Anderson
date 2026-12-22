import Mathlib.Analysis.Calculus.MeanValue

/-! Upper right difference quotients suffice to propagate the simultaneous
comparison bounds. The observable may take values in a metric space. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped Topology
set_option maxHeartbeats 260000

variable {X : Type*} [PseudoMetricSpace X] {a b V : ℝ} {f : ℝ → X}

def Slow (f : ℝ → X) (a b V : ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧ ∀ t ∈ Ico a b, ∀ r > V,
    ∀ᶠ u in 𝓝[>] t, dist (f u) (f t) ≤ r*(u-t)

theorem Slow.cost (h : Slow f a b V) (hab : a ≤ b) : dist (f b) (f a) ≤ V*(b-a) := by
  let g (t : ℝ) := dist (f t) (f a)
  have hc : ContinuousOn g (Icc a b) := (continuous_id.dist continuous_const).comp_continuousOn h.1
  have hb : ∀ t ∈ Ico a b, HasDerivWithinAt (fun u => V*(u-a)) V (Ici t) t := by
    intro t _
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul V).hasDerivWithinAt
      (s := Ici t)
  refine image_le_of_liminf_slope_right_le_deriv_boundary hc
    (by simp [g] : g a ≤ V*(a-a)) (by fun_prop) (B' := fun _ => V) hb ?_
    (right_mem_Icc.mpr hab)
  intro t ht r hr
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  apply Eventually.frequently
  filter_upwards [h.2 t ht s hs,self_mem_nhdsWithin] with u hu ht'
  have hp := sub_pos.mpr (mem_Ioi.mp ht')
  rw [slope_def_field,div_lt_iff₀ hp]
  exact ((sub_le_iff_le_add.mpr (dist_triangle (f u) (f t) (f a))).trans hu).trans_lt
    (mul_lt_mul_of_pos_right hsr hp)

end Critical.Trajectory
