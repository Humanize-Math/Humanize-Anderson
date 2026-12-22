import Critical.TransitArcLegCharges
import Critical.TransitArcMeanSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanSourceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem correct_signal (hv : StronglyMeasurable V) (he : V = b.V)
    (h : Secure b t x K) (hi : Integrable Y ν₀) :
    LinearFlow.Meter.mean ν₀ (LinearFlow.Meter.signal t x (c.corrected b t x Y)) =
      LinearFlow.Meter.mean ν₀ (tangentEntry b t x Y x) := by
  obtain ⟨a,ha⟩ := c.screen_evolve hv he h
  let G := MotionData.charge (U:=c.response) (reaction b t x)
  funext k
  have hh : Integrable (fun z => LinearFlow.Meter.entry (torusOperatorMode 1 k) (G z)) ν₀ ∧
      (∫ z, LinearFlow.Meter.entry (torusOperatorMode 1 k) (G z) ∂ν₀) = 0 :=
    ha.linear (fun z => (h.solve z).2) (Lens.Annular.entry (torusOperatorMode 1 k))
  have hg : Integrable (LinearFlow.Meter.signal t x G k) ν₀ := hh.1.const_mul ((refSum t x k)^2)
  have he' : LinearFlow.Meter.signal t x (c.corrected b t x Y) k = fun z =>
      LinearFlow.Meter.signal t x Y k z + LinearFlow.Meter.signal t x G k z := by
    funext z
    simp only [LinearFlow.Meter.signal,corrected,G,Pi.add_apply,LinearFlow.Meter.differential,LinearFlow.Meter.entry,
      ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,mul_add]
  rw [LinearFlow.Meter.mean,LinearFlow.Meter.mean,he',integral_add (signal_integrable hi t x k) hg]
  have hz : (∫ z, LinearFlow.Meter.signal t x G k z ∂ν₀) = 0 := by
    simp only [LinearFlow.Meter.signal,LinearFlow.Meter.differential,integral_const_mul,hh.2,mul_zero]
  rw [hz,add_zero]
  simp only [tangentEntry,moved_self,LinearFlow.Meter.signal]

end Source
end Shot
end Gauge
end Critical.Shield.Method.Vary
