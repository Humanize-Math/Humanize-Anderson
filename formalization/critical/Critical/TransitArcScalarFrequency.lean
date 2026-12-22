import Critical.TangentFlowRecords
import Critical.TransitArcScalarPole

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovArcPhaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovArcPhaseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Shot

variable (h : s.Room w)
theorem records_frequency (hm : MovingProbes m)
    (σ : ℝ) (X : Bloc) {b : ℕ} (hj : b ≤ s.grid.k) (hy : y ∈ s.grid.arc b) :
    ∀ i j, (angularAction h b).Frequency i j (h.records σ X b y i j).value := by
  let r := angularAction h b
  let u := h.readTape hj hy
  have he (z : UnitTorus) (t : Shield.Method.Tape b) (f : H) :
      u.field (r.shift z t) (torusTranslationIsometry z f) =
        torusTranslationIsometry z (u.field t f) := by
    have hS : u.S = (Real.exp (-u.s))^2 := rfl
    refine Medium.shift (p:=u.medium h.cube t rfl hS)
      (q:=u.medium h.cube (r.shift z t) rfl hS) (transport_matrix h.cube z) ?_ f
    exact (hm.replay s.grid h.symbol s.rolling_good.2.1.1 b h.data.i B h.data.c
      h.data.kinetic z t (transport_matrix h.cube z) b).1
  intro i j
  have hu : (h.records σ X b y i j).value =
      (fun z => ⟪e i,u.field (r.read z) (e j)⟫_ℂ) := by
    funext z
    let c := h.contact hj hy
    change ⟪e i,arcPotential c.a c.b y z (e j)⟫_ℂ = _
    have he := c.arc_field z
    rw [show -c.s = y from neg_neg _] at he
    rw [he]
    exact h.read_exact hj hy (e i) (e j) z
  rw [hu]
  exact Cubic.Action.mode u.field u.field_meas he i j

end Room
end Gauge
end Critical.Shield.Method.Vary
