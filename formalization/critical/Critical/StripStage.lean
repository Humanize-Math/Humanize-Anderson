import Critical.StripConstruct
import Critical.StripBody
import Critical.RadialSpacing

/-! On one interval the active fields are chosen simultaneously for
all initial masses. The only data required for their construction are
local choices on the compact working sets. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart
set_option maxHeartbeats 320000

structure Rules where
  K : ℝ
  δ : ℝ
  c : ℝ
  size : 1280 ≤ K
  power : 0 < δ
  rate : 0 < c
  tests : ℝ → ℕ → Sensors Body
  domain : ℝ → ℕ → Set (ℝ × Body × Body)

namespace Rules
variable (r : Rules) {N L : ℝ}

def Local (N : ℝ) : Prop :=
  ∀ n, activeStrip N n → IsCompact (r.domain N n) ∧
    (r.tests N n).LocalChoice (r.domain N n) (velocities Body.kinetic (moveCost r.K N r.δ))

def Follows (p : StripChain Body (-L) (-N)) : Prop :=
  0 < p.n ∧ (∀ x, p.Budget Body.kinetic x r.K N r.δ r.c) ∧
    ∀ j < p.n, ∃ n : ℕ, Slot n (p.time j) (p.time (j+1)) ∧
      (p.field j).Smooth ∧ (r.tests N n).Works (r.domain N n) (p.field j) ∧
      ∀ x t, t ∈ p.arc j → dist (Body.kinetic (p.piece x j t)) (Body.kinetic (p.node x j))
        ≤ (1/(n:ℝ)^4)/2

theorem build (h : r.Local N) (hn : 2*r.K ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N) :
    ∃ p : StripChain Body (-L) (-N), r.Follows p := by
  have hh : 1 ≤ N := by linarith only [hn,r.size]
  obtain ⟨p,v,hp,hw,hb,hc⟩ := Grid.construct Body.kinetic (r.tests N) (r.domain N)
    r.size hh r.power r.rate hn (a := -L) (by linarith) (neg_le_neg hl) le_rfl h
  refine ⟨p.schedule v,hp,hb,?_⟩
  intro j hj
  exact ⟨p.label j,p.scheduled v hj,(hw j hj).1,(hw j hj).2,fun x t => hc x j hj t⟩

theorem build_all (h : ∀ᶠ N in atTop, r.Local N) :
    ∀ᶠ k in atTop, ∀ i : Cutoff, 1 ≤ i.length → k < i.last → ∀ n < i.last+1-k,
    ∃ p : StripChain Body (-i.stopLength n) (-i.stopLength (n+1)), r.Follows p := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (2*r.K)))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T)] with k hk
  intro i hi hj n hn
  obtain ⟨h₁,h₂⟩ := ht _ (hk.trans (i.stop_lower hi hj hn))
  have hs := i.stop_separation hi (show n ≤ i.last by omega)
  exact r.build h₁ h₂ (by linarith only [hs.1,h₂,r.size]) hs.2

end Rules
end Critical.Trajectory
