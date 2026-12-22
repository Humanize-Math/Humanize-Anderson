import Critical.TransitArcLegSingleBundle
import Critical.TransitArcSpanColumns
import Critical.TransitArcMotionPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legSpanBundleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance legSpanBundleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legSpanBundleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

structure SpanBundle (s : Gauge W φ m B A) (j : ℕ) (x : State)
    (t : ℝ) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (N ξ σ C α : ℝ) where
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  home : s.Room (-A,x,0)
  d : home.RawMotion j Γ I
  ht : 0 < t/512
  response : PhysicalMotion d ht a Y σ N ξ C α

attribute [local instance] SpanBundle.meas

def SpanBundle.single
    (h : SpanBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α)
    (hu : SpanColumns W φ m B J R ξ N C α) (hl : N ≤ A) (hm : A ≤ 2*N)
    (hx : Trajectory.Body.Safe β J A x) (hsmall : ‖kinetic x‖ ≤ β/1024)
    (hi : MeanPath.Interior (s.sample x) P R 0)
    (p : s.Shot y) (hstart : -A+Real.log 32/2 ≤ y) (hy : y < -β*A)
    (w : MotionReady W φ m B ξ C α N) (hs : 0 ≤ σ)
    (hf : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) (τ (-y)/(β/2)))
    (ha : LinearFlow.Meter.Safe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a (τ (-y)/(β/2)))
    (q₀ : KernelReader W Y) :
    SingleBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α :=
  ⟨h.Γ,h.I,h.home,h.d,h.ht,fun ha => hu s hl hm hx hsmall hi p hstart hy ha h.ht,
    h.response.close w hl p (by linarith only [hstart,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)])
      hy hs hf ha q₀⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
