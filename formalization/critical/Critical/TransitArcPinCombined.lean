import Critical.TransitArcPinBands
import Critical.TransitArcSpreadApply

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinCombinedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcPinCombinedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ξ : ℝ}

variable {β : ℝ}



def PinBounds (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (N ξ σ : ℝ) : Prop :=
  PinAngular μ d t a P N ξ σ ∨
    ∀ s ∈ Ioo (0:ℝ) 1, ∀ {K : ℝ}, Safe d t a K → t ≤ 1 → 1 ≤ N → 0 ≤ σ →
      Nonempty (PinMix μ d t a P s N ξ σ)

theorem PinBounds.thin (h : PinBounds μ d t a P N ξ σ) (hr : PinReady d t a M (N^ξ))
    (hn : 1 ≤ N) (hs : 0 < σ) (hp : Mark P) (hξ : 0 < ξ) :
    ThinAngular μ d t a P N (N^ξ) (N^(2*ξ)*σ) := by
  refine PinAngular.thin ?_ hr (zero_lt_one.trans_le hn) hs
  rcases h with h|h
  · exact h
  exact ⟨fun s hu => Or.inr ((h s hu hr.safe hr.small hn hs.le).some.charges hr.safe hp (Ioo_subset_Icc_self hu)
      hn hξ hs.le),
    fun s hu => (h s hu hr.safe hr.small hn hs.le).some.tests hr.safe hp (Ioo_subset_Icc_self hu)⟩

end Critical.LinearFlow.Meter
