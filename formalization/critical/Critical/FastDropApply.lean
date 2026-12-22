import Critical.FastDropBalance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropApplySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropApplyOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open ProbabilityTheory
namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r J E : ℝ}

structure Localized (μ : Measure Ω) (b f : ℝ → Modes.Sample Ω) (r s t : ℝ)
    (a L : Coordinates.Kinetic) (P Q : Ω → Op) (σ A B : ℝ) : Prop where
  large : 0 < A
  small : 0 < B
  initial : variance (ordinary (b r) t a 0) μ ≤ A^2
  initialMark : variance (observed (b r) t a L (changeScreen (b r) s t a P) σ) μ ≤ A^2
  pair : ∃ C : ℝ, Scatter μ (Drop.pair b f r t a) C B
  secants : ∃ C : ℝ, ∀ᶠ u in 𝓝[≠] r, Scatter μ
    (secantFee b f r t a L (changeScreen (b r) s t a P) Q σ u) C B

theorem Arc.insert (h : Arc b f r s t a J M H) (g : Localized μ b f r s t a L P Q σ A B)
    (hp : Mark P) (hq : Mark Q)
    (hd : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) s a z) (P z) r)
    (he : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (f u) t a z) (Q z) r) :
    Insertion μ (b r) (f r) t a L (changeScreen (b r) s t a P) Q σ A B := by
  refine ⟨g.large,g.small,g.initial,g.initialMark,?_,?_⟩
  · have hh : ordinary (f r) t a 0 - ordinary (b r) t a 0 = pair b f r t a := by
      ext z
      exact unmarked (difference h.stop.self_of_nhds h.after.self_of_nhds
        h.principal.self_of_nhds z) (h.after.self_of_nhds.symmetric z) _ _
    rw [hh]
    exact g.pair.choose_spec.variance
  obtain ⟨C,hC⟩ := g.secants
  have h₀ := h.start.self_of_nhds.transport_mark h.stop.self_of_nhds hp
  refine variance_lim ((h.after.self_of_nhds.observed_mem L hq σ).sub
    (h.stop.self_of_nhds.observed_mem L h₀ σ)) hC ?_
  filter_upwards [hd,he] with z hz hz'
  exact h.price_limit hq L σ hz hz'

end Drop
end Critical.LinearFlow.Meter

