import Critical.TransitArcScalarJoin
import Critical.TransitArcPinAllowance
import Critical.SpatialRestartOrbitSources
import Critical.SpatialRestartOrbitPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitBundleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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
local instance orbitBundleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitBundleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates


variable {δ : ℝ}


local notation "α₀" => kinetic x
local notation "U₀" => s.gridPhase (s.grid.firstFace y) x


/-- The compensating noise is sampled on a tape that can continue after the
measurement time. The spin law is required only for the measured prefix. -/
structure OrbitBundle (s : Gauge W φ m B A) (j : ℕ) (x : State)
    (t : ℝ) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (N ξ σ C α : ℝ) where
  home : s.Room (-A,x,0)
  ht : 0 < t/512
  supply : ∃ c : Shot.Source s (s.gridPhase j x).V,
    Nonempty c.Readouts ∧ StronglyMeasurable (c.b.average c.ρ) ∧
    BaseMotion W ht (LinearFlow.Meter.moved (s.gridPhase j x) t a
      (c.corrected (s.gridPhase j x) t a Y) (kinetic x)) (Real.sqrt t) (t^2*σ) N ξ C α

theorem OrbitBundle.of_motion (h : s.Room (-A,x,0)) {i : ℕ} (d : h.RawMotion i Γ I)
    (hi : j ≤ i) (hj : j ≤ s.grid.k) (ha : 1 ≤ A)
    (hu : (motionBudget s:ℝ)*‖h.combined (coord (i+1)) j‖ ≤ (β/2)^2 * Shot.speed m A)
    (hbase : BaseMotion W hr (LinearFlow.Meter.moved (s.gridPhase j x) t a
      (Y + Shot.MotionData.charge (U:=d.response j) (reaction (s.gridPhase j x) t a))
      (kinetic x)) (Real.sqrt t) (t^2*σ) N ξ C α) :
    Nonempty (OrbitBundle s j x t a Y N ξ σ C α) := by
  obtain ⟨c,he,hread,hstrong⟩ := d.earlier_reads ha hi hj hu (h.phase_potential j)
  refine ⟨⟨h,hr,c,hread,hstrong,?_⟩⟩
  rw [Shot.Source.corrected,he]
  exact hbase

theorem OrbitBundle.of_net (h : s.Room (-A,x,0)) {i : ℕ} (d : h.RawMotion i Γ I)
    (hi : j ≤ i) (hj : j ≤ s.grid.k) (ha : 1 ≤ A)
    (hu : (motionBudget s:ℝ)*‖h.combined (coord (i+1)) j‖ ≤ (β/2)^2 * Shot.speed m A)
    (hbase : BaseMotion W hr
      (Y + Shot.MotionData.charge (U:=d.response j) (reaction (s.gridPhase j x) t (kinetic x)))
      (Real.sqrt t) (t^2*σ) N ξ C α) :
    Nonempty (OrbitBundle s j x t (kinetic x) Y N ξ σ C α) := by
  apply OrbitBundle.of_motion (hr:=hr) h d hi hj ha hu
  simpa only [show ∀ Q, LinearFlow.Meter.moved (s.gridPhase j x) t (kinetic x) Q
    (kinetic x) = Q from fun Q => funext (moved_self _ _ _ _)] using hbase

end Room
end Gauge
end Critical.Shield.Method.Vary

