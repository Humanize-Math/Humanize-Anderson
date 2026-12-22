import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! Section 10. Time is minus the physical length. The second input
of the drift is frozen throughout one piece. The drift is taken after
extension off the working region. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

structure StripField (E : Type*) [NormedAddCommGroup E] where
  v : ℝ → E × E → E
  C : ℝ≥0
  K : ℝ≥0
  bound : ∀ t p, ‖v t p‖ ≤ C
  lip : ∀ t, LipschitzWith K (v t)
  cont : ∀ p, Continuous (fun t => v t p)

namespace StripField
variable (v : StripField E)

omit [NormedSpace ℝ E] in
theorem slice (t : ℝ) (z : E) : LipschitzWith v.K (fun x => v.v t (x,z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := (v.lip t).dist_le_mul (x,z) (y,z)
  simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using h

def lifted (t : ℝ) (x : E × E) : E × E := (v.v t x,0)

omit [NormedSpace ℝ E] in
theorem lifted_lip (t : ℝ) : LipschitzWith v.K (v.lifted t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Prod.dist_eq]
  simp only [lifted,dist_self,max_eq_left dist_nonneg]
  exact (v.lip t).dist_le_mul x y

theorem solve [CompleteSpace E] (hab : a ≤ b) (x z : E) :
    ∃ f : ℝ → E, f a = x ∧ ∀ t ∈ Icc a b, HasDerivAt f (v.v t (f t,z)) t := by
  let R := (v.C:ℝ) * max (b+1-a) (a-(a-1))
  have hl : 0 ≤ max (b+1-a) (a-(a-1)) := le_max_of_le_right (by linarith)
  have ho : IsPicardLindelof (fun t y => v.v t (y,z)) (a-1) a (b+1) x v.K R v.C :=
    ⟨⟨by linarith,by linarith⟩,mul_nonneg v.C.prop hl,
      fun t _ => (v.slice t z).lipschitzOnWith,fun y _ => (v.cont (y,z)).continuousOn,
      fun t _ y _ => v.bound t (y,z),le_rfl⟩
  obtain ⟨f,hf,hs⟩ := ho.exists_forall_hasDerivWithinAt_Icc_eq x
  refine ⟨f,hf,?_⟩
  intro t ht
  have h₁ : a-1 < t := by linarith only [ht.1]
  have h₂ : t < b+1 := by linarith only [ht.2]
  exact (hs t ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)

variable [CompleteSpace E] (hab : a ≤ b)

def solution (x z : E) := (v.solve hab x z).choose

theorem starts (x z : E) : v.solution hab x z a = x :=
  (v.solve hab x z).choose_spec.1

theorem solves (x z : E) (ht : t ∈ Icc a b) :
    HasDerivAt (v.solution hab x z) (v.v t (v.solution hab x z t,z)) t :=
  (v.solve hab x z).choose_spec.2 t ht

theorem path (x z : E) : ContinuousOn (v.solution hab x z) (Icc a b) :=
  fun _ ht => (v.solves hab x z ht).continuousAt.continuousWithinAt

theorem variation (x z : E) {s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    dist (v.solution hab x z t) (v.solution hab x z s) ≤ v.C * dist t s := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun _ hu => (v.solves hab x z hu).differentiableAt)
    (fun u hu => by rw [(v.solves hab x z hu).deriv]; exact v.bound u _) hs ht

end StripField
end Critical.Trajectory
