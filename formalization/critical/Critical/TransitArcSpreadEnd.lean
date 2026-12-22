import Critical.TransitArcSpreadLegs
import Critical.TransitArcPinTerminal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadEndSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

variable {G₂ F₁ : Ω → E₀} {D₀ : ℝ} {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

open RealAxis
variable {η Z K : ℝ} {a₀ : HeatSymbol} {b₀ : Seed.Cover (Real.sqrt t)}


variable {β ξ : ℝ}

def EndLegs (ν : ProbabilityMeasure Ω) (d : Modes.Sample Ω) (t : ℝ)
    (a L : Coordinates.Kinetic) (N Z : ℝ) : Prop :=
  ∃ (a₀ : HeatSymbol) (b : Seed.Cover (Real.sqrt t)) (K D κ : ℝ), LegPrices K D κ Z ∧
    Legs ν b (smoothColumn a₀ d t a) (smoothEnergy a₀ d t a L)
      (t*K*(Real.sqrt N)⁻¹) (K*‖L‖*(Real.sqrt N)⁻¹) D κ

theorem EndLegs.spread (h : EndLegs ν d t a L N Z) (ht : 0 < t) (hu : t ≤ 1)
    (ha : ‖a‖ ≤ 1/8) (hl : ‖L‖ ≤ 1) (hn : 0 < N) (hz : 0 ≤ Z) :
    SpreadAt μ₀ (jetEnergy d t a L) (Z/N) := by
  obtain ⟨a₀,b,K,D,κ,hh,hg⟩ := h
  have he : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
  have hb : ‖L‖*(Real.sqrt N)⁻¹*(Real.sqrt N)⁻¹*Z ≤ Z/N := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl he) he) hz) ?_
    rw [one_mul,← sq,inv_pow,Real.sq_sqrt hn.le,mul_comm,div_eq_mul_inv]
  have hs := hh.bound ht hg (leg_product ht hh.size he he (norm_nonneg L)
    (by norm_num : |(1:ℝ)| ≤ 2)) hb (by positivity) hz
  have hh' := strip_screen a₀ ht ha L
  have h₀ (z : Ω) : jetEnergy d t a L z = 1 *
      (⟪smoothColumn a₀ d t a z,smoothEnergy a₀ d t a L z⟫_ℂ).re := by
    rw [jetEnergy,quadratic,one_mul,hh'.pair]
    rfl
  exact hs.spread (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu) (by positivity) h₀

end Critical.LinearFlow.Meter
