import Critical.StripPass
import Critical.ClockAdjacent
import Critical.StripChord

/-! A measurement made on a full strip can be reused at the
dyadic nodes. The matrix readings and the scalar reading use the
same partition even when the comparison is read in reverse. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart FixedMass TwoLoop Body
open scoped FixedMass Topology
set_option maxHeartbeats 320000

def Body.Neighbors (r : Rules) (L N : ℝ) (x y : Body) : Prop :=
  ∃ (e f : Endpoint) (b : Partition r.K N r.δ r.c),
    AtPoint e N y ∧ AtPoint f L x ∧
    Measured e r.K N r.δ ∧ Measured f r.K N r.δ ∧
    e.run.time e.run.n = f.run.time f.run.n ∧
    FiniteTest (G y) (G x) e f r.K ∧
    b.Readings (G y) (G x) (e.run.value e.run.n) (f.run.value f.run.n)

variable {L N t : ℝ} {x : Body} {p : StripChain Body (-L) (-N)}
  {j : ℕ} {U : ℕ → ℝ → Prop} {r : Rules}

theorem StripChain.Paired.neighbors (h : p.Paired r x U j t) (hf : r.Follows p)
    (hj : j < p.n) (ht : t ∈ p.arc j) (hu : p.Until U j t) (he : -t = N) :
    Body.Neighbors r L N x (p.piece x j t) := by
  obtain ⟨e,f,h₁,h₂,h₃,h₄,htime,⟨F,hd,hf',he',hh⟩,hy,G,H,hm⟩ := h
  rw [he] at h₂
  have hb := hf.2.1 x
  refine ⟨f,e,(hb.prefix hj ht).travel,h₂,h₁,h₄,h₃,htime.symm,⟨F,hd,hf',hh,he'⟩,
    (hy hb hj ht hu).swap,H,G,?_⟩
  intro l k hl
  obtain ⟨h₁,h₂,h₃⟩ := hm l k hl
  exact ⟨h₂,h₁,(h₃ hb hj ht hu).swap⟩

end Critical.Trajectory
