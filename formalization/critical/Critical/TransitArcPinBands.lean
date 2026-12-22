import Critical.TransitArcShapeBands
import Critical.TransitArcPinReady

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinBandsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcPinBandsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ξ : ℝ}

variable {β : ℝ}


structure PinAngular (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (N ξ σ : ℝ) : Prop where
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SignedJoined μ d t a P s (N^ξ/N) (N^(2*ξ)*σ/N)
  tested : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Nonempty (PinTests μ d t a P s i j (N^ξ*σ))

omit [IsProbabilityMeasure μ] in
theorem PinAngular.thin (h : PinAngular μ d t a P N ξ σ) (hr : PinReady d t a M (N^ξ))
    (hn : 0 < N) (hs : 0 < σ) :
    ThinAngular μ d t a P N (N^ξ) (N^(2*ξ)*σ) := by
  have he : N^ξ*(N^ξ*σ) = N^(2*ξ)*σ := by
    rw [← mul_assoc,← Real.rpow_add hn,two_mul]
  have hb (s : ℝ) (hs' : s ∈ Ioo (0:ℝ) 1) (i j : Fin 4) :=
    hr.bound hs' (by positivity : 0 ≤ N^ξ*σ) (h.tested s hs' i j).some
  simp only [he] at hb
  exact ⟨by positivity,by positivity,h.joined,fun s hs i j => (hb s hs i j).1,
    fun s hs i j => Or.inr (hb s hs i j).2⟩

end Critical.LinearFlow.Meter
