import Critical.TransitArcSpreadWindow
import Critical.TransitArcEndMoments

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinRestSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

variable {b : ℝ → Modes.Sample Ω} {U : ℝ → Coordinates.Kinetic} {r β W ξ : ℝ}

structure RestMoments (μ : Measure Ω) [IsProbabilityMeasure μ] (b : ℝ → Modes.Sample Ω) (t : ℝ)
    (U : ℝ → Coordinates.Kinetic) (r : ℝ) (a L : Coordinates.Kinetic)
    (W A N β ξ : ℝ) : Prop where
  mean : ∀ i j, |cosine (Meter.mean μ (residual (b r) t (U r) a)) i j| ≤ A/4
  marked : ∀ i j, |cosine (Meter.mean μ (residualMark b t U a r)) i j| ≤ A*(W/N)/2
  connected : (∃ J : ℝ, 0 ≤ J ∧ 2*(jetPrice*‖L‖*J) ≤ A/N ∧
    JetCost μ (ordinary (b r) t a 0) (vector (b r) t a 0) (vector (b r) t a 0) t J) ∨
    SpreadAt μ (jetEnergy (b r) t a L) (A/N/(2*endSpread β N)) ∨
    EndLegs (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω) (b r) t a L N (Real.sqrt (N^ξ))

theorem RestMoments.complete (h : RestMoments μ b t U r a L W A N β ξ)
    (g : Safe (b r) t a M) (hb : 0 < β) (hn : 0 < N)
    (hu : t ≤ 1) (hl : ‖L‖ ≤ 1)
    (he : Real.sqrt (N^ξ)/N ≤ A/N/(2*endSpread β N))
    (hx : N*primary μ (b r) t a ≤ 256/β) :
    EndMoments μ b t U r a L W A N := by
  refine ⟨h.mean,h.marked,?_⟩
  rcases h.connected with h'|h'|h'
  · exact Or.inl h'
  · exact Or.inr (g.origin.final_cov hb hn hx h')
  have hf := h'.spread g.origin.positive hu g.origin.small hl hn (Real.sqrt_nonneg _)
  exact Or.inr (g.origin.final_cov hb hn hx (hf.increase he))

end Critical.LinearFlow.Meter
