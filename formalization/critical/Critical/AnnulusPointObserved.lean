import Critical.AnnulusPointPrice
import Critical.ClockProfilePredict


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointObservedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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


open Trajectory (direction)

local notation "Bloc" => Tangent.Match.Velocity MatrixData
open Tangent.Match
open TwoLoop.Return.Difference
open TwoLoop.Physical (obs)

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace y

def expected (σ : ℝ) (X : Bloc) :=
  ∫ z in h.safe (j₀), p.forwardMap h σ z X ∂ν₀

theorem paired_released (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc) :
    p.pairedSymbol h hw σ X =
      Reading.released h.data.G (a₀).S (p.expected h σ X) := by
  have he (k : Grid 4) : p.spectrum h hw σ X k =
      p.factorAt h k * obs k (p.expected h σ X) := by
    change p.factorAt h k * (∫ z in h.safe (j₀), obs k (p.forwardMap h σ z X) ∂ν₀) = _
    rw [expected,← (obs k).integral_comp_comm (p.finite_forward h hw σ X)]
  funext k
  rw [pairedSymbol_apply,Fourth.even_apply,he,he,factorAt,factorAt,TwoLoop.Physical.symbol_even,
    Reading.released,Reading.raw,div_pow,Contact.base]
  ring

theorem paired_estimate (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc)
    (hu : (a₀).S ≤ 1) :
    Fourth.Estimate (p.pairedSymbol h hw σ X) (Fourth.size (p.pairedSymbol h hw σ X)) := by
  rw [p.paired_released h hw σ X]
  exact Reading.released_estimate h.cube (a₀).positive hu _

def centerValue (σ : ℝ) (X : Bloc) (x : UnitTorus × UnitTorus) :=
  Reading.report (a₀).positive (Reading.projected (p.expected h σ X)) x

theorem center_bound (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (X : Bloc)
    (hu : (a₀).S ≤ 1) (x : UnitTorus × UnitTorus) :
    let f := p.pairedSymbol h hw σ X
    ‖p.centerValue h σ X x‖ ≤ Reading.charge *
      (|(a₀).S * f 0| + ‖Tangent.Match.project f‖ + Fourth.limit (a₀).S f) :=
  Reading.charge_bound h.cube (a₀).positive hu (p.paired_released h hw σ X) x

end Shot
end Gauge
end Critical.Shield.Method.Vary
