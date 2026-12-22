import Critical.TransitArcSpreadPrices

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadLegsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def smoothColumn (a₀ : HeatSymbol) (d : Modes.Sample Ω) (t : ℝ)
    (x : Coordinates.Kinetic) (z : Ω) := stripHeat a₀ t (vector d t x 0 z)

def smoothEnergy (a₀ : HeatSymbol) (d : Modes.Sample Ω) (t : ℝ)
    (x L : Coordinates.Kinetic) (z : Ω) :=
  stripJet a₀ t x L (smoothColumn a₀ d t x z)

def smoothCross (a₀ : HeatSymbol) (t : ℝ) (x L : Coordinates.Kinetic) (Q : Ω → Op) (z : Ω) :=
  stripJet a₀ t x L (stripHeat a₀ t (marked e₀ (refSum t x 0) (Q z)))

structure ThermalLegs (ν : ProbabilityMeasure Ω) (a₀ : HeatSymbol) (b : Seed.Cover (Real.sqrt t))
    (d : Modes.Sample Ω) (a : Coordinates.Kinetic) (s : ℝ) (Q : Ω → Op)
    (η σ K D κ : ℝ) : Prop where
  plain : Legs ν b (fun _ => e₀) (smoothColumn a₀ d t (line a s))
    (16*t) (t*K*η⁻¹) D κ
  quadratic : Legs ν b (smoothColumn a₀ d t (line a s)) (smoothEnergy a₀ d t (line a s) (-a))
    (t*K*η⁻¹) (K*‖a‖*η⁻¹) D κ
  marked : Legs ν b (fun _ => e₀) (fun z => stripHeat a₀ t (Q z e₀))
    (16*t) (t^2*K*σ) D κ
  cross : Legs ν b (smoothColumn a₀ d t (line a s)) (smoothCross a₀ t (line a s) (-a) Q)
    (t*K*η⁻¹) (K*‖a‖*σ) D κ

theorem ThermalLegs.moments (h : ThermalLegs ν a₀ b₀ d a s G η σ K D₀ κ)
    (hh : LegPrices K D₀ κ Z) (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8)
    (hs : s ∈ Icc (0:ℝ) 1) (hz : 0 ≤ Z) (hn : 1 ≤ η) (hσ : 0 ≤ σ) :
    SplitMoments μ₀ b₀ d t a s G (stripHeat a₀ t) (stripJet a₀ t (line a s) (-a)) (Z/η) σ := by
  have hn' := zero_lt_one.trans_le hn
  have he := inv_nonneg.mpr hn'.le
  obtain ⟨hp,hp'⟩ := shape_zero ht hu (line_norm ha hs)
  refine ⟨strip_connector a₀ ht ha hs,
    hh.bound ht h.plain (leg_plain ht hh.size hp hp' he) (le_of_eq (by ring)) he hz,
    ⟨η,hn,?_,?_⟩,?_⟩
  · exact hh.bound ht h.quadratic
      (leg_product ht hh.size he he (norm_nonneg a) (by norm_num : |(1:ℝ)| ≤ 2))
      (le_of_eq (by ring)) (by positivity) hz
  · exact hh.bound ht h.marked (leg_marked ht hh.size hp hp' hσ)
      (by rw [mul_div_cancel₀ _ hn'.ne']) hσ hz
  · exact hh.bound ht h.cross
      (leg_product ht hh.size he hσ (norm_nonneg a) (by norm_num : |(2:ℝ)| ≤ 2))
      (le_of_eq (by ring)) (by positivity) hz

end Critical.LinearFlow.Meter
