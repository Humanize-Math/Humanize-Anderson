import Critical.TransitArcLegFactor
import Critical.TransitArcLegChecks
import Critical.TransitArcLegMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegSwitchedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ScoreNoise

namespace Room

variable {x : State} {h : s.Room (-A,x,0)}
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Lens.Annular LinearFlow.Meter Shield.Alarm.OffBall
variable {a : Coordinates.Kinetic} {t : ℝ}


def kernelReader (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k)
    (ha : Secure (s.gridPhase j x) t a K) :
    KernelReader W (reaction (s.gridPhase j x) t a) :=
  KernelReader.fromBound (h.reaction_reader hj ha).choose_spec.1
    (h.reaction_reader hj ha).choose_spec.2 (h.reaction_strong ha)
    (.of_forall fun z => (ha.solve z).2)

variable {a₀ L₀ : Coordinates.Kinetic} {η C D₀ κ : ℝ} {p : Seed.Cover (Real.sqrt t)}

def switchedReader (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k)
    (ha : Secure (s.gridPhase j x) t a K) (hx : ‖a₀‖ ≤ 1/8) :
    KernelReader W (switchedColumn (s.gridPhase j x) ha.positive hx ha.small) :=
  ((h.kernelReader hj ha).subConst (switchedGreen ha.positive hx ha.small)).scaleBy
    (refSum t a 0:ℂ)

theorem switched_rows (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k)
    (ha : Secure (s.gridPhase j x) t a K) (hx : ‖a₀‖ ≤ 1/8) (hr : 0 < t/512)
    (h₁ : ReaderTests p hr (h.switchedReader hj ha hx) (C*(t*η⁻¹)) D₀ κ)
    (h₂ : ReaderTests p hr ((h.switchedReader hj ha hx).left (stripJet flatLeg t a L₀))
      (C*(‖L₀‖*η⁻¹)) D₀ κ) :
    CenteredKernel W p hr (s.gridPhase j x) a L₀ η C D₀ κ :=
  switch_kernel ha.positive hx ha.small hr h₁.rows h₂.rows

end Room
end Gauge
end Critical.Shield.Method.Vary
