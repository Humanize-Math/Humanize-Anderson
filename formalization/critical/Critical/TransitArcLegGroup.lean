import Critical.TransitArcLegGridSource
import Critical.TransitArcLegTwins
import Critical.TransitArcLegTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legGroupFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w)
local instance legGroupSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legGroupBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


structure TwinColumn (s : Gauge W φ m B A) (j : ℕ) (x : State)
    (p : Seed.Cover (Real.sqrt t)) (hr : 0 < t/512)
    {a₀ a : Coordinates.Kinetic} (hx : ‖a₀‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8)
    (L₀ : Coordinates.Kinetic) (N C D₀ κ : ℝ) : Prop where
  plain : TwinTests W p hr (switchedColumn (s.gridPhase j x)
    (by linarith only [hr]) hx ha) (C*(t*(Real.sqrt N)⁻¹)) D₀ κ
  mixed : TwinTests W p hr (fun z => stripJet flatLeg t a L₀*
    switchedColumn (s.gridPhase j x) (by linarith only [hr]) hx ha z)
    (C*(‖L₀‖*(Real.sqrt N)⁻¹)) D₀ κ

omit [Nonempty Ω] in
theorem twin_column (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k)
    (ha : Secure (s.gridPhase j x) t a K) (hx : ‖a₀‖ ≤ 1/8)
    (e : TwinColumn s j x p hr hx ha.small L₀ N C D₀ κ) :
    CenteredKernel W p hr (s.gridPhase j x) a L₀ (Real.sqrt N) C D₀ κ :=
  switch_kernel ha.positive hx ha.small hr
    (e.plain.rows (h.switchedReader hj ha hx))
    (e.mixed.rows ((h.switchedReader hj ha hx).left (stripJet flatLeg t a L₀)))

def RawMotion.marked {h : s.Room (-A,x,0)} (d : h.RawMotion j Γ I)
    (t : ℝ) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) :=
  Y + Shot.MotionData.charge (U:=d.response j) (reaction (s.gridPhase j x) t a)

structure TwinMotion {h : s.Room (-A,x,0)} (d : h.RawMotion j Γ I)
    (p : Seed.Cover (Real.sqrt t)) (hr : 0 < t/512)
    (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (σ C D₀ κ : ℝ) : Prop where
  response : ∀ u ∈ Ioo (0:ℝ) 1, TwinTests W p hr
    (LinearFlow.Meter.moved (s.gridPhase j x) t a (d.marked t a Y) (line a u)) (C*(t^2*σ)) D₀ κ
  mixed : ∀ u ∈ Ioo (0:ℝ) 1, TwinTests W p hr (fun z =>
    stripJet flatLeg t (line a u) (-a)*((refSum t (line a u) 0:ℂ) •
      LinearFlow.Meter.moved (s.gridPhase j x) t a (d.marked t a Y) (line a u) z))
      (C*(‖-a‖*σ)) D₀ κ

end Room
end Gauge
end Critical.Shield.Method.Vary
