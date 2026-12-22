import Critical.TangentFlatCells
import Critical.TransitFlatAssembly
import Critical.AnnulusHeatGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance terminalGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


variable {h : s.Room w} {Γ I : Type} [MeasurableSpace Γ]

def earlier (d : GridPairs Γ I A) (level : I → ℕ) (k : ℕ) : GridPairs Γ I A where
  active := d.active.filter (fun t => level t.1 < k)
  weight := d.weight
  denom := d.denom
  level := d.level
  cell := d.cell
  radius := d.radius
  center := d.center
  measured := d.measured
  pos := d.pos
  width := d.width
  apart t i hi := d.apart t i (Finset.mem_filter.mp hi).1
  count := (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans d.count
  coeff i hi := d.coeff i (Finset.mem_filter.mp hi).1

theorem earlier_zero (d : GridPairs Γ I A) (level : I → ℕ) :
    (earlier d level 0).active = ∅ := by
  simp [earlier]

namespace FlatTape
variable (p : FlatGrid A β θ) (hr : Prepared p.cells (annulus A θ) A (Tangent.Radii.window A C))
local notation "Ix" => Tag p.cells (annulus A θ)

def pairSet (h : s.Room w) (k : ℕ) : GridPairs UnitTorus (Ix) A :=
  earlier (hr.pairs (fun i => s.grid.firstFace (p.atTime i))
    (fun i => (s.flat_shot p i).denominator h)
    (fun i => (s.flat_shot p i).denominator_lower h)) (fun t => t.1.1.val) k

theorem noPairs (h : s.Room w) : (pairSet p hr h 0).active = ∅ :=
  earlier_zero _ _

theorem pair_before (h : s.Room w) (k : ℕ) (i : Ix × Ix) (hi : i ∈ (pairSet p hr h k).active) :
    i.1.1.1.val < k ∧ (pairSet p hr h k).level i.1 = s.grid.firstFace (p.atTime i.1.1.1) :=
  ⟨(Finset.mem_filter.mp hi).2,rfl⟩

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
