import Critical.TangentThermalVariation
import Critical.TangentFlowRecords
import Critical.TangentFlowWarmRoom

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalWarmRoomForceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalWarmRoomForceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable (h : s.Room w)

def sourceFees (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (σ : ℝ) (X : Bloc) (C : ℝ) : Prop :=
  let v := forward σ w.2.1.2.1 X
  let s := radiusTime y
  let K := C/4000257
  charge₂ (ν₀) (h.heatedForm hj hy v) s ≤ s*K ∧
  h.responseSize hj hy v K ∧
  Cubic.Stencil s (2048*K)
    (Cubic.Warm.smooth s (fun k => (Cubic.disconnected (ν₀)
      (Readout.reference h.data) y (h.records σ X j y) k).re))

theorem source_force (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (hc : h.sourceFees hj hy σ X C)
    (hk : ∀ k, radiusTime y ≤ Cubic.weight (radiusTime y) k) :
    Cubic.ThermalVariation (Cubic.force (ν₀) (Readout.reference h.data) y (h.records σ X j y))
      (radiusTime y) (radiusTime y) (Cubic.pairCost (2048*C)) := by
  let v := forward σ w.2.1.2.1 X
  have hh := h.observation_time hj hy
  rw [show (h.contact hj hy).S = radiusTime y by
    change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]] at hh
  have he := h.records_balanced hm σ X hj hy
  have hp := h.finite_jet hw hj v
  have hv := h.active hj hy
  obtain ⟨hb,hr,hd⟩ := hc
  exact (full_force (h.form_line hw hj hy v) (h.form_bands hj hy σ X) hb hd
    (h.response_columns hw hj hy σ X hr) he
    (hv.admissible (h.safe_meas hj) hp)
    (hv.sources (h.safe_meas hj) hp he) hk hh).thermal (Alarm.Mass.pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary


