import Critical.TransitFlatPhysical
import Critical.TangentThirdStep
import Critical.TangentThirdConveyor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatPhysicalRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



namespace FlatTape
local notation "Column" => Tangent.Match.Velocity MatrixData
variable (d : FlatTape h Γ I)

def cubic (i : ℕ) := ((d.shot i).channels h d.start).cost ν₀ ((Real.exp (d.atTime i))^2)

def projected (i : ℕ) :=
  Shot.firstFourth ((d.shot i).pairedSymbol h d.around d.start) (Real.exp (d.atTime i))

def bill := d.charges d.cubic d.projected

theorem fourth (i : ℕ) (X : Column) : d.bill.F i X = d.projected i X := by
  unfold bill charges
  by_cases hi : i = 0
  · subst i
    have hr : Real.exp (d.atTime 0) = d.start := by
      rw [d.first,Real.exp_log ((Real.exp_pos _).trans_le d.length)]
    simp only [if_true,projected,hr]
  simp only [if_neg hi]

theorem F_nonnegative (i : ℕ) (X : Column) : 0 ≤ d.bill.F i X := by
  rw [d.fourth i X]
  exact TwoLoop.Return.Difference.Fourth.limit_nonnegative (sq_nonneg _) _

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
