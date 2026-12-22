import Critical.TangentFlowWarmTest
import Critical.TangentDuoGrid
import Critical.TangentSlotPulseNoise

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoHeatLineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel Shot Cubic.Warm
namespace Room

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2

def heatLine (h : s.Room w) (a : Contact (ℕ → Ω) β) (l : ℕ) (z : ℕ → Ω)
    (F : UnitTorus → UnitTorusL2) (p : Ends) : (D₁) →L[ℝ] ℂ :=
  let v := fun x => a.G z (F x)
  (((innerSL ℂ (v p.1)).comp
     (ContinuousLinearMap.apply ℂ UnitTorusL2 (v p.2))).restrictScalars ℝ).comp
    (h.jointRate (π₁) l z)

end Room
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)



def batch (k i : ℕ) := (FlatTape.pairSet b.grid b.ready h k).active.filter
  (fun p => i ≤ p.1.1.1.val)

def hits (D : ℕ) (x t : UnitTorus) (p : Ix × Ix) : ℝ :=
  if dist x (place p.1 t) < A^D/b.grid.cells p.1.1.1 then 1 else 0

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem hits_meas (D : ℕ) (x : UnitTorus) (p : Ix × Ix) :
    Measurable (fun t => b.hits D x t p) :=
  Measurable.ite (measurableSet_lt
    (measurable_const.dist (place_measured p.1)) measurable_const)
    measurable_const measurable_const

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem hits_size (D : ℕ) (x t : UnitTorus) (p : Ix × Ix) :
    ‖b.hits D x t p‖ ≤ 1 := by
  unfold FlatBoard.hits
  split <;> simp

def hitSum (k : ℕ) (X : Column) (i D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) :=
  ∫ t, ∑ p ∈ b.batch k i, b.hits D x t p * ‖(b.terminalMotion k X).perturb.term t p z‖


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
