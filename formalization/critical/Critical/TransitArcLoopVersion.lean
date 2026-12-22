import Critical.TransitArcLoopFlow

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


structure Loops (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ)
    (Y : ℝ → Channels Ω) : Prop where
  regular : ∀ k l, Cycle a t (fun s => plain μ (Y s) k l) (triangle μ (Y t)) k l
      (plain μ (Y t) k l * Z μ (Y t) k) (plain μ (Y t) k l * Z μ (Y t) l)
  tangent : ∀ k l, Cycle a t (fun s => marked μ (Y s) k l) (variation μ (Y t)) k l
      (vertex μ (Y t) k l k) (vertex μ (Y t) k l l)

variable {Y Y' : ℝ → Channels Ω}

theorem Loops.congr (h : Loops μ a t Y') (he : ∀ u, Version μ (Y u) (Y' u)) :
    Loops μ a t Y := by
  have hp (s k l) : plain μ (Y s) k l = plain μ (Y' s) k l :=
    same_pair (he s k l).left (he s l k).left
  have hm (s k l) : marked μ (Y s) k l = marked μ (Y' s) k l :=
    (he s k l).second (he s l k)
  have ht : triangle μ (Y t) = triangle μ (Y' t) :=
    funext fun k => funext fun l => funext fun j =>
      same_triple (he t l k).left (he t k j).left (he t j l).left
  have hv : variation μ (Y t) = variation μ (Y' t) :=
    funext fun k => funext fun l => funext fun j =>
      (he t l k).third (he t k j) (he t j l)
  have hz (k) : Z μ (Y t) k = Z μ (Y' t) k := same_avg (he t k k).left
  have hb (k) : B μ (Y t) k = B μ (Y' t) k := same_avg (he t k k).right
  constructor
  · intro k l
    simp only [hp,ht,hz]
    exact h.regular k l
  intro k l
  simp only [hm,hv,vertex,hp,hz,hb]
  exact h.tangent k l

theorem loops_of_active [IsFiniteMeasure μ] {U M : Ω → UnitTorusOperator} {v : Trajectory.Body}
    {E : Set Ω} (h : Active a t U) (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (hb : Balanced μ (readings a U v E M t)) : Loops μ a t (readings a U v E M) := by
  obtain ⟨_,Y,hy,hv⟩ := h.representative v he hi
  have hp := (hv t).balance hb
  exact Loops.congr (Y':=Y) ⟨plain_cycle hy hp,marked_cycle hy hp⟩ hv

end Critical.Tangent.Cubic.Feed
