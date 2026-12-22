import Critical.TransitArcLegTiltApply
import Critical.TransitArcShapeTable
import Critical.TransitArcLegBundle
import Critical.TransitArcLegTailApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legTiltColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance legTiltColumnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legTiltColumnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall LinearFlow.Meter.Trace.Growth
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


def CloseColumn (s : Gauge W φ m B A) (j : ℕ) (x : State)
    (hr : 0 < t/512) {a₀ a : Coordinates.Kinetic} (hx : ‖a₀‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8)
    (N ξ C α : ℝ) : Prop :=
  NearKernel W hr (switchedColumn (s.gridPhase j x)
    (by linarith only [hr]) hx ha) (Real.sqrt t) (t*(Real.sqrt N)⁻¹) N (ξ/2) C α

omit [Nonempty Ω] in
theorem CloseColumn.twins {hx : ‖a₀‖ ≤ 1/8}
    (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k) (hn : ‖a₀‖ ≤ 1/32)
    (ha : Secure (s.gridPhase j x) t a (t/(β/2))) (hz : ‖a‖ ≤ 1/32)
    (e : CloseColumn s j x hr hx ha.small N ξ C α)
    (ht : t ≤ 1) (hπ : 2*Real.pi*Real.sqrt t ≤ 1)
    (hv : ∀ z, Decay.Prepared ((s.gridPhase j x).V z) (Real.sqrt t) heatCost)
    (hf : ReferenceWindow (β/2) heatCost β₀ N) (hk : α ≤ β₀)
    (hc : 1 ≤ C) (hm : N ≤ A) (hw : StripWindow C α ξ κ N) (p : Seed.Cover (Real.sqrt t)) :
    TwinColumn s j x p hr hx ha.small L₀ N (legLimit ξ N) (legLimit ξ N) κ := by
  have hp := ha.positive
  have hu := Real.sqrt_pos.mpr hp
  have hn' : 1 ≤ N := by
    obtain ⟨_,_,_,_,_,e,_,_⟩ := hw
    exact e.large
  have h₀ := zero_lt_one.trans_le hn'
  have hg := hf.plain hk hu (Real.sqrt_le_one.mpr ht) hπ (Real.sq_sqrt hp.le) h.cube hx hn
    (h.principal_gridPhase _) hv ha hr hc hm hn' e
  exact ⟨hw.plain hu (h₀.le.trans hm) (by positivity) hg p,
    hw.initial hp ht hπ (h₀.le.trans hm) (h.switchedReader hj ha hx).strong hz L₀ hg p⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
