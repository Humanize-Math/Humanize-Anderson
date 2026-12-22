import Critical.StripField

/-! Initial positions and anchors may both vary. Their joint distance
is propagated through a fixed piece using Grönwall's inequality. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

namespace StripField
variable [CompleteSpace E] (v : StripField E) (hab : a ≤ b)

def pair (p : E × E) (t : ℝ) : E × E := (v.solution hab p.1 p.2 t,p.2)

theorem pair_solves (p : E × E) (ht : t ∈ Icc a b) :
    HasDerivAt (v.pair hab p) (v.lifted t (v.pair hab p t)) t :=
  (v.solves hab p.1 p.2 ht).prodMk (hasDerivAt_const _ _)

theorem pair_path (p : E × E) : ContinuousOn (v.pair hab p) (Icc a b) :=
  fun _ ht => (v.pair_solves hab p ht).continuousAt.continuousWithinAt

theorem stability (p q : E × E) (ht : t ∈ Icc a b) :
    dist (v.solution hab p.1 p.2 t) (v.solution hab q.1 q.2 t) ≤
      dist p q * Real.exp (v.K * (t-a)) := by
  have hh : dist (v.pair hab p a) (v.pair hab q a) ≤ dist p q := by
    simp only [pair,v.starts,Prod.mk.eta,le_refl]
  have hs := dist_le_of_trajectories_ODE v.lifted_lip
    (v.pair_path hab p) (fun _ hx =>
      (v.pair_solves hab p ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (v.pair_path hab q) (fun _ hx =>
      (v.pair_solves hab q ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) hh t ht
  rw [Prod.dist_eq] at hs
  exact (le_max_left _ _).trans hs

theorem data (ht : t ∈ Icc a b) :
    LipschitzWith ⟨Real.exp (v.K * (t-a)),(Real.exp_pos _).le⟩
      (fun p : E × E => v.solution hab p.1 p.2 t) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  exact (v.stability hab p q ht).trans_eq (mul_comm _ _)

def advance (x : E) (t : ℝ) := v.solution hab x x t

theorem start (x : E) : v.advance hab x a = x := v.starts hab x x

theorem advance_cont (ht : t ∈ Icc a b) :
    Continuous (fun x => v.advance hab x t) :=
  (v.data hab ht).continuous.comp (continuous_id.prodMk continuous_id)

theorem end_cont : Continuous (fun x => v.advance hab x b) :=
  v.advance_cont hab (right_mem_Icc.mpr hab)

theorem advance_deriv (x : E) (ht : t ∈ Icc a b) :
    HasDerivAt (v.advance hab x) (v.v t (v.advance hab x t,x)) t :=
  v.solves hab x x ht

theorem drift (x : E) (ht : t ∈ Icc a b) :
    dist (v.advance hab x t) x ≤ v.C * (t-a) := by
  have hh := v.variation hab x x ht (left_mem_Icc.mpr hab)
  rw [v.starts,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  exact hh

end StripField
end Critical.Trajectory
