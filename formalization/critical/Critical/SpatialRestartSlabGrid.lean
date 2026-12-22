import Critical.SpatialRestartSlabRows
import Critical.SpatialRestartMacroSensor
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroSlabGridSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabGridBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)


local notation "η₁" => (1/100000000 : ℝ)
variable {ε D : ℝ}

/-- The older compensated direction is tested only at mesh times in the
specified interval. These are precisely the available discrete measurements. -/
def GridReadings (k : ℕ) (X : Column) (v : Input) (a N H ε t D : ℝ) : Prop :=
  ∀ i ≤ endIndex, b.grid.atTime i ∈ Icc (t - D*Real.log A) t →
    ∀ p : Ends, Capped ((ν₀).restrict (h.safe ((level) i))) 128
      (fun z => Reading.report (h.contact (s.flat_shot b.grid i).bound
        (s.flat_shot b.grid i).arc).positive
        (b.earlierMark k X v a (s.flat_shot b.grid i) z) p) (Real.exp (ε*N^((η₁)/2))*H)

/-- A fine mesh level containing one of the coarse readings. -/
def containsReading (t D : ℝ) (i : ℕ) : Prop :=
  ∃ r ≤ endIndex, b.grid.atTime r ∈ Icc (t - D*Real.log A) t ∧ (level) r = i

/-- Only one point of each selected fine interval is needed. -/
def AlignedReadings (k : ℕ) (X : Column) (v : Input) (a N H ε t D : ℝ) : Prop :=
  ∀ i, ∀ hi : i+1 < s.grid.k, b.containsReading t D i →
    let r := s.full_trial hi
    HeatRows ((ν₀).restrict (h.safe (s.grid.firstFace (s.grid.logPoint (i+1)))))
      (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive
      (Real.exp (ε*N^((η₁)/2))*H)

/-- Geometric separation of the selected fine intervals, with a large
enough gap at the top to transfer both old heat columns. -/
def Spaced (t D : ℝ) (n j : ℕ) : Prop :=
  ∃ pick : Fin (2*n+1) → ℕ,
    (∀ m, b.containsReading t D (pick m) ∧ pick m < j ∧
       A*s.grid.t (pick m+1) ≤ s.grid.t (j+1) ∧
       s.grid.t (j+1) ≤ A^(thermalSpan n)*s.grid.t (pick m+1)) ∧
    ∀ m r, m < r → A^2*s.grid.t (pick r+1) ≤ s.grid.t (pick m+1)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
