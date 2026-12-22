import Critical.StripFrame
import Critical.CapTransport

/-! The mean just before a reset is evaluated with the old anchor.
The node value at the same time uses the new anchor and the new
scheme. The last node may also use a different recording scheme. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
variable [CompleteSpace E] (p : StripChain E a b) (x : E)
    {z w : ℕ → ℝ} {V J : ℝ}

def Travels (x : E) (z w : ℕ → ℝ) (V : ℝ) : Prop :=
  ∀ j < p.n, ∃ F : ℝ × E × E → ℝ,
    F (p.time j,p.node x j,p.node x j) = z j ∧
    F (p.time (j+1),p.node x (j+1),p.node x j) = w j ∧
    Slow (F ∘ p.frame x j) (p.time j) (p.time (j+1)) V

theorem travel_of_local (F : ℕ → ℝ × E × E → ℝ)
    (h₀ : ∀ j < p.n, F j (p.time j,p.node x j,p.node x j) = z j)
    (h₁ : ∀ j < p.n, F j (p.time (j+1),p.node x (j+1),p.node x j) = w j)
    (hl : ∀ j < p.n, ∀ t ∈ p.arc j, NearLip (F j) (p.frame x j t))
    (hr : ∀ j < p.n, ∀ t ∈ p.arc j, LocalRay (F j) (p.frame x j t)
      (direction ((p.field j).joint (p.frame x j t))) V) :
    p.Travels x z w V := by
  intro j hj
  exact ⟨F j,h₀ j hj,h₁ j hj,p.transport x (j := j) (Subset.refl _)
    (hl j hj) (fun t ht => hr j hj t (Ico_subset_Icc_self ht))⟩

variable {p x}

theorem Travels.bound (h : p.Travels x z w V) (j : ℕ) (hj : j < p.n) :
    |w j-z j| ≤ V*(p.time (j+1)-p.time j) := by
  obtain ⟨F,h₀,h₁,hs⟩ := h j hj
  have hh := hs.cost (p.le j)
  rwa [Function.comp_apply,Function.comp_apply,p.at_start,p.at_end,h₀,h₁,Real.dist_eq] at hh

def Travels.held {L₀ L₁ : ℝ} {p : StripChain E (-L₀) (-L₁)}
    (h : p.Travels x z w V) (hs : ∀ j < p.n, |z (j+1)-w j| ≤ J) :
    Cap.HeldMean L₀ L₁ (z 0) (z p.n) :=
  Cap.HeldMean.of_variation p.n p.time z w p.start p.stop p.order h.bound hs

theorem Travels.motion {L₀ L₁ : ℝ} {p : StripChain E (-L₀) (-L₁)}
    (h : p.Travels x z w V) (hs : ∀ j < p.n, |z (j+1)-w j| ≤ J) :
    ∃ r : Cap.HeldMean L₀ L₁ (z 0) (z p.n), r.k = p.n ∧ r.V = V ∧ r.J = J :=
  ⟨h.held hs,rfl,rfl,rfl⟩

end StripChain
end Critical.Trajectory
