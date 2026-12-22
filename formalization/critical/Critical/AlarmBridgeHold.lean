import Critical.LinearLifts
import Critical.StripFrame
import Critical.StripBody

/-! Transport of the fixed measured fast coordinates on a real strip.
Each physical arc supplies a chord piece, with both endpoint changes
charged separately. Reflect the range to read from the lower cutoff. -/
noncomputable section
namespace Critical.Trajectory.StripChain
open Filter Set Metric Secant LinearFlow MeasureTheory
open scoped NNReal Topology
set_option maxHeartbeats 320000

variable {N K κ : ℝ} {a b : Fast} {x : Body}

private theorem chord (y z : Fast) {B : ℝ} (h : ‖z-y‖ ≤ B) :
    Piece (fun t : ℝ => y + t • (z-y)) 0 B := by
  refine ⟨continuous_const.add (continuous_id.smul continuous_const),?_,fun _ => z-y,?_,?_⟩
  · have hs : LipschitzWith ‖z-y‖₊ (fun t : ℝ => t • (z-y)) := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_eq_norm,← sub_smul,norm_smul,dist_eq_norm,mul_comm]
      rfl
    exact ⟨_,((LipschitzWith.const y).add hs).lipschitzOnWith⟩
  · exact .of_forall fun t => by simpa using (((hasDerivAt_id' t).smul_const (z-y)).const_add y)
  exact .of_forall fun _ _ => by rwa [sub_zero]

structure Carrier (p : StripChain Body (-(2*N)) (-N)) (x : Body) (a b : Fast)
    (F : ℕ → ℝ × Body × Body → Fast) (z : ℕ → Fast) (K κ : ℝ) : Prop where
  size : (p.n : ℝ) ≤ K * N^5
  high : z 0 = b
  low : z p.n = a
  along : ∀ i < p.n, ∀ t ∈ p.arc i, NearLip (F i) (p.frame x i t) ∧
    LocalRay (F i) (p.frame x i t)
      (direction ((p.field i).joint (p.frame x i t))) (K*Real.exp (-(8*κ)*N))
  toll : ∀ i < p.n, ‖z (i+1)-F i (p.frame x i (p.time (i+1)))‖ +
    ‖F i (p.frame x i (p.time i))-z i‖ ≤ Real.exp (-(8*κ)*N)

theorem Carrier.held {p : StripChain Body (-(2*N)) (-N)}
    {F : ℕ → ℝ × Body × Body → Fast} {z : ℕ → Fast}
    (h : p.Carrier x a b F z K κ) (hn : 0 < N) : Secant.Held a b K N κ := by
  let R (y : Fast) := a+b-y
  let u (i : ℕ) := R (F i (p.frame x i (p.time i)))
  let v (i : ℕ) := R (F i (p.frame x i (p.time (i+1))))
  have he (y z : Fast) : ‖R y - R z‖ = ‖y-z‖ := by
    rw [show R y - R z = z-y by unfold R; abel,norm_sub_rev]
  refine ⟨p.n,R ∘ z,fun i t => u i + t • (v i-u i),fun i => p.time (i+1)-p.time i,
    by simp [R,h.high],by simp [R,h.low],h.size,?_,?_⟩
  · rw [Finset.sum_range_sub,p.start,p.stop]
    linarith
  intro i hi
  refine ⟨sub_nonneg.mpr (p.le i),chord _ _ ?_,?_⟩
  · have hh := p.transport x (j := i) (F := F i) (V := K*Real.exp (-(8*κ)*N))
      (Subset.refl _) (fun t ht => (h.along i hi t ht).1)
      (fun t ht => (h.along i hi t (Ico_subset_Icc_self ht)).2)
    have hc := hh.cost (p.le i)
    rw [dist_eq_norm,mul_comm (K*Real.exp _)] at hc
    exact (he _ _).le.trans hc
  simp only [one_smul,add_sub_cancel,zero_smul,add_zero,Function.comp_apply]
  simpa only [u,v,he,add_sub_cancel] using h.toll i hi

end Critical.Trajectory.StripChain

