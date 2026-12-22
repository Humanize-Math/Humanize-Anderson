import Critical.TransitArcLoopPieces

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open LinearFlow.Meter Set
local notation "dir" => TwoLoop.Return.Difference.direction

variable {Y : ℕ → ℝ → Channels Ω} {J F : ℕ → ℝ → Coordinates.Kinetic}
    {N σ r y : ℝ} {i j : ℕ} {tick : ℕ → ℝ}

theorem LoopControl.integrated (h : LoopControl μ a Y J F tick i j r y N σ)
    (hn : 0 < N) (hs : 0 < σ) (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (he : Each tick i j r y (fun n t => Loops μ a t (Y n) ∧ HasDerivAt (J n) (F n t) t ∧
      J n t = Match.project (paired μ (Y n t)) ∧ (∀ k, conj (B μ (Y n t) k) = B μ (Y n t) k) ∧
      Reflected μ a t (Y n t)))
    (hc : ∀ t k, coeff a t (-k) = coeff a t k) :
    Each tick i j r y (fun n u => Directions μ a u (Y n u) (J n u) (pairSize N (packet N σ) r u)) := by
  intro n hn' t ht hu p q k l
  have hp : 0 < packet N σ := by unfold packet Origin.root;positivity
  refine advance_loop (Y:=contrastPath μ a Y J k l) (F:=contrastVelocity μ a Y J F k l)
    l hn hp hm hi ?_ ?_ (h.start p q l) (h.turns p q l) n hn' t ht hu
  · intro m hm' z hz hv
    have hg := he m hm' z hz hv
    exact hg.1.contrast_deriv hg.2.1 k l
  intro m hm' z hz hv
  obtain ⟨_,_,hj,hr,hf⟩ := he m hm' z hz hv
  exact (h.terms m hm' z hz hv p q l).rate
    (by rw [hj]; exact align_project hr p q) (hc z k) hf

end Critical.Tangent.Cubic.Feed
