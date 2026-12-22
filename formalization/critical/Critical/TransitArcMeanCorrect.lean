import Critical.TransitArcMeanSource
import Critical.TransitArcMeanPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanCorrectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L R A M y : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}



open Lens.Annular LinearFlow.Meter Tangent.Cylindrical

namespace Source

variable {V R : (ℕ → Ω) → Operator} (c : Source g V)


variable {b : Modes.Sample (ℕ → Ω)} {x : Coordinates.Kinetic} {t u : ℝ}
variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}
variable {κ K₀ D₀ : ℝ} {p : Seed.Cover (Real.sqrt t)}



variable {a : Coordinates.Kinetic}

theorem correct_moved (h : Secure b t a K) (g' : Secure b t x M)
    (Q : (ℕ → Ω) → Operator) :
    LinearFlow.Meter.moved b t a (c.corrected b t a Q) x =
      c.corrected b t x (LinearFlow.Meter.moved b t a Q x) := by
  unfold corrected
  rw [← charge_moved h g' c.response]
  funext z
  simp only [LinearFlow.Meter.moved,LinearFlow.Meter.transport,Pi.add_apply,add_mul,mul_add]

theorem corrected_physical (hv : StronglyMeasurable V) (he : V = b.V)
    (h : Secure b t a K) (g' : Secure b t x M)
    (hi : Integrable (LinearFlow.Meter.moved b t a Y x) ν₀) :
    LinearFlow.Meter.mean ν₀ (LinearFlow.Meter.signal t x
      (LinearFlow.Meter.moved b t a (c.corrected b t a Y) x)) =
    LinearFlow.Meter.mean ν₀ (LinearFlow.Meter.signal t x
      (LinearFlow.Meter.moved b t a Y x)) := by
  rw [c.correct_moved h g',c.correct_signal hv he g' hi]
  funext k
  simp only [LinearFlow.Meter.mean,tangentEntry,moved_self,LinearFlow.Meter.signal]

end Source
end Shot
end Gauge
end Critical.Shield.Method.Vary
