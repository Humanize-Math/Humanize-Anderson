import Critical.TransitFlatPairs
import Critical.TransitFlatObservation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance terminalMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Room.GridMotion.empty (d : h.GridMotion j Γ I) (he : d.pairs.active = ∅)
    (l : ℕ) : d.response l = 0 := by
  have ha (t : Γ) : d.perturb.active t = ∅ := he
  funext z
  change h.jointRate (coord (j+1)) l z (d.perturb.average (d.offset : Measure Γ) z) = 0
  simp only [Motion.average,Motion.raw,ha,Finset.sum_empty,integral_zero,map_zero]

namespace FlatTape
variable (p : FlatGrid A β θ) (hr : Prepared p.cells (annulus A θ) A (Tangent.Radii.window A C))
local notation "Ix" => Tag p.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
variable (h : s.Room w)

def sampleRows (Y : Board.Rows Ω A) : Raw.Scan Ω UnitTorus (Ix) A where
  G i t z := (Y i.1.1).read (place i t) z
  measured i := (Y i.1.1).measured.comp
    (((place_measured i).comp measurable_fst).prodMk measurable_snd)
  bound i t z := (Y i.1.1).bound (place i t) z

variable (Y : Column → Board.Rows Ω A)

def perturbation (k : ℕ) (X : Column) :
    h.GridMotion (s.grid.firstFace (p.atTime k)) UnitTorus (Ix) where
  offset := ⟨volume,⟨by rw [torusVolume4]; norm_num⟩⟩
  pairs := pairSet p hr h k
  measures := (sampleRows p (Y X)).observations W (h.channels _)

theorem measured_cost (k : ℕ) (X : Column) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l t x, |(perturbation p hr h Y k X).measures.G l t x| ≤ M :=
  ⟨Real.exp (10*A),(Real.exp_pos _).le,(sampleRows p (Y X)).frozen_bounded W _⟩

theorem initial_zero (X : Column) (l : ℕ) :
    (perturbation p hr h Y 0 X).response l = 0 :=
  (perturbation p hr h Y 0 X).empty (noPairs p hr h) l

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
