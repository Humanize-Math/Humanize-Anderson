import Critical.TangentDuoSimultaneous
import Critical.TransitArcPrefixProbesBounds
import Critical.TransitArcScalarRows
import Critical.TransitArcTurnWindows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarInputsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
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

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match




theorem path_inputs
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hβ : β ≤ 1/100000000) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ J in atTop, ∀ f > (0:ℝ), f ≤ β/32 → ∀ d ≥ (0:ℝ),
    ∀ᶠ N in atTop, ∀ M ≥ N, PathInputs W φ m B J R f d N M hβ := by
  filter_upwards [Room.ordinary_windows W φ m b hB hT hR,
    Room.evidence_windows W φ m b hB hT (R:=R),
    Room.fold_windows W φ m b hB hT (R:=R),
    Room.turn_prices W φ m b hB hT (R:=R),
    Room.angle_windows W φ m b hB hT hR] with J ho he hf ht ha f hp hpf d hd
  obtain ⟨A,hA⟩ := eventually_atTop.1
    ((Batch.probe_switch_rates W φ m B d f b.profiles (by linarith only [hβ]) hp hpf).and
      (Room.mass_switch_laws W φ m B))
  filter_upwards [ho,he f hp d hd,hf f hp d hd,ht f hp d hd,ha,
    scalar_at_base W φ m b.profiles B J hβ,origin_at_base W φ m B J hβ,
    Room.reflected_laws W φ m B,eventually_ge_atTop A]
    with N ho he hf ht ha hs h₀ hr hn M hM
  obtain ⟨⟨hl,hb⟩,hm⟩ := hA M (hn.trans hM)
  exact ⟨ht,hl,he,b.moving,hb,hs,h₀,hm,ho,hr,hf,ha⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
