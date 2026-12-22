import Critical.StripPartial
import Critical.StripBarrier

/-! A measurement controlled by the local choices on each visited
piece has a uniform transport budget on every prefix. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
variable [CompleteSpace E] {p : StripChain E a b} {x : E} {j : ℕ} {V J y : ℝ}
    {F : ℕ → ℝ × E × E → ℝ} {U : ℕ → ℝ → Prop}

structure Along (p : StripChain E a b) (x : E) (U : ℕ → ℝ → Prop)
    (F : ℕ → ℝ × E × E → ℝ) (V J : ℝ) : Prop where
  local_bound : ∀ i < p.n, ∀ u ∈ p.arc i, U i u →
    NearLip (F i) (p.frame x i u) ∧ LocalRay (F i) (p.frame x i u)
      (direction ((p.field i).joint (p.frame x i u))) V
  reset : ∀ i, i+1 < p.n → U i (p.time (i+1)) → U (i+1) (p.time (i+1)) →
    |p.seen x F (i+1) (p.time (i+1))-p.seen x F i (p.time (i+1))| ≤ J

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Until.at_time (h : p.Until U j t) {i : ℕ} (hi : i ≤ j) {s : ℝ}
    (hs : s ∈ p.arc i) (ht : s ≤ t) : U i s := by
  rcases hi.eq_or_lt with rfl|hl
  · exact h.2 _ ⟨hs.1,ht⟩
  exact h.1 i hl s hs

theorem Along.to_partial (h : p.Along x U F V J) (hj : j < p.n) (ht : t ∈ p.arc j)
    (hu : p.Until U j t) (he : |y-p.seen x F j t| ≤ J) :
    p.Partial x F j t V J y := by
  refine ⟨?_,?_,he⟩
  · intro i hi
    have hs : Icc (p.time i) (min (p.time (i+1)) t) ⊆ p.arc i :=
      Icc_subset_Icc le_rfl (min_le_left _ _)
    have hh (s) (hz : s ∈ Icc (p.time i) (min (p.time (i+1)) t)) :=
      h.local_bound i (hi.trans_lt hj) s (hs hz)
        (hu.at_time hi (hs hz) (hz.2.trans (min_le_right _ _)))
    exact p.transport x hs (fun s hz => (hh s hz).1)
      (fun s hz => (hh s (Ico_subset_Icc_self hz)).2)
  intro i hi
  exact h.reset i (Nat.lt_of_le_of_lt hi hj)
    (hu.1 i hi _ (right_mem_Icc.mpr (p.le i)))
    (hu.at_time hi (left_mem_Icc.mpr (p.le (i+1))) ((p.order hi).trans ht.1))

theorem Along.held {L : ℝ} {p : StripChain E (-L) b} (h : p.Along x U F V J)
    (hj : j < p.n) (ht : t ∈ p.arc j) (hu : p.Until U j t)
    {z : ℝ} (hz : p.seen x F 0 (p.time 0) = z) (he : |y-p.seen x F j t| ≤ J) :
    ∃ r : Cap.HeldMean L (-t) z y, r.k ≤ p.n ∧ r.V = V ∧ r.J = J := by
  rw [← hz]
  obtain ⟨r,hr,hV,hJ⟩ := (h.to_partial hj ht hu he).held ht
  exact ⟨r,hr.le.trans hj,hV,hJ⟩

end StripChain
end Critical.Trajectory
