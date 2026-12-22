import Critical.StripLocalReading

noncomputable section
namespace Critical.Trajectory.StripChain
open Filter Set Topology Body
set_option maxHeartbeats 260000

variable {X : Type*} [PseudoMetricSpace X] {a b t V E : ℝ}
  {p : StripChain Body a b} {x : Body} {j : ℕ} {F : ℝ → Body → X}

theorem cost_at (h : ∀ i < p.n, p.time i < p.time (i+1) → p.LocalReading x i F V E)
    (he : 0 ≤ E) (hj : j < p.n) (ht : t ∈ p.arc j) :
    dist (F (-t) (p.piece x j t)) (F (-p.time j) (p.node x j)) ≤ (t-p.time j)*V+2*E := by
  rcases ht.1.eq_or_lt with rfl|hu
  · rw [p.left,dist_self,sub_self,zero_mul,zero_add]
    positivity
  exact (h j hj (hu.trans_le ht.2)).cost ht

theorem node_cost (h : ∀ i < p.n, p.time i < p.time (i+1) → p.LocalReading x i F V E)
    (he : 0 ≤ E) (hj : j ≤ p.n) :
    dist (F (-p.time j) (p.node x j)) (F (-a) x) ≤ (p.time j-a)*V+j*(2*E) := by
  induction j with
  | zero =>
    simp [p.start,p.initial]
  | succ j ih =>
    have hh := cost_at h he (show j < p.n from hj) (right_mem_Icc.mpr (p.le j))
    rw [p.right] at hh
    refine (dist_triangle _ _ _).trans ((add_le_add hh (ih (Nat.le_of_succ_le hj))).trans ?_)
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem reading_cost (h : ∀ i < p.n, p.time i < p.time (i+1) → p.LocalReading x i F V E)
    (hv : 0 ≤ V) (he : 0 ≤ E) (hj : j < p.n) (ht : t ∈ p.arc j) :
    dist (F (-t) (p.piece x j t)) (F (-a) x) ≤ (b-a)*V+p.n*(2*E) := by
  have hc := cost_at h he hj ht
  have hn := node_cost h he hj.le
  have hu := ht.2.trans ((p.order (show j+1 ≤ p.n from hj)).trans_eq p.stop)
  have he' : (j:ℝ)+1 ≤ p.n := by exact_mod_cast (show j+1 ≤ p.n from hj)
  refine (dist_triangle _ _ _).trans ((add_le_add hc hn).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hu hv,mul_le_mul_of_nonneg_right he' he]

end Critical.Trajectory.StripChain
