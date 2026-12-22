import Critical.StripInteriorRate

/-! A bound on a one-sided derivative in the metric of the observation
space, including the two endpoints by continuity. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart Topology Body
set_option maxHeartbeats 260000

variable {X : Type*} [PseudoMetricSpace X] {a b t V E : ℝ}
  {p : StripChain Body a b} {x : Body} {j : ℕ}

theorem right_dist {f : ℝ → X} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, ContinuousAt f t)
    (hr : ∀ t ∈ Ioo a b, ∀ r > V, ∀ᶠ u in 𝓝[>] t, dist (f u) (f t) ≤ r*(u-t)) :
    dist (f b) (f a) ≤ (b-a)*V := by
  have hh : |dist (f b) (f a) - dist (f a) (f a)| ≤ (b-a)*V := by
    refine right_cost (f := fun t => dist (f t) (f a)) hab
      (fun t ht => (hc t ht).dist continuousAt_const) ?_
    intro t ht r hr'
    filter_upwards [hr t ht r hr'] with u hu
    rw [Real.dist_eq]
    exact (abs_dist_sub_le _ _ _).trans hu
  simpa only [dist_self,sub_zero,abs_of_nonneg dist_nonneg] using hh

namespace StripChain

def LocalReading (p : StripChain Body a b) (x : Body) (j : ℕ)
    (F : ℝ → Body → X) (V E : ℝ) : Prop :=
  ∃ G : ℝ × Body × Body → X, ∀ u ∈ p.arc j,
    dist (G (p.frame x j u)) (F (-u) (p.piece x j u)) ≤ E ∧
    ContinuousAt G (p.frame x j u) ∧
    (u ∈ Ioo (p.time j) (p.time (j+1)) →
      NearLip G (p.frame x j u) ∧
      Ray G (p.frame x j u) (direction ((p.field j).joint (p.frame x j u))) V)

variable {F : ℝ → Body → X}

theorem LocalReading.cost (h : p.LocalReading x j F V E) (ht : t ∈ p.arc j) :
    dist (F (-t) (p.piece x j t)) (F (-p.time j) (p.node x j)) ≤ (t-p.time j)*V+2*E := by
  obtain ⟨G,hg⟩ := h
  have hs : Icc (p.time j) t ⊆ p.arc j := Icc_subset_Icc le_rfl ht.2
  have hh : dist (G (p.frame x j t)) (G (p.frame x j (p.time j))) ≤ (t-p.time j)*V := by
    refine right_dist (f := G ∘ p.frame x j) ht.1 ?_ ?_
    · exact fun u hu => (hg u (hs hu)).2.1.comp (p.frame_deriv x (hs hu)).continuousAt
    intro u hu r hr
    have hu' := hs (Ioo_subset_Icc_self hu)
    obtain ⟨h₁,h₂⟩ := (hg u hu').2.2 ⟨hu.1,hu.2.trans_le ht.2⟩
    exact h₂.follow h₁ (p.frame_deriv x hu') hr
  have hl := (hg (p.time j) (left_mem_Icc.mpr (p.le j))).1
  rw [p.left] at hl
  have hu := (hg t ht).1
  rw [dist_comm] at hu
  exact (dist_triangle _ _ _).trans ((add_le_add hu
    ((dist_triangle _ _ _).trans (add_le_add hh hl))).trans (by linarith))

end StripChain
end Critical.Trajectory
