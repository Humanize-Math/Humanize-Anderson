import Critical.TransitArcLegSource
import Critical.TransitArcLegMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegChargeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open MotionData
variable {b : Modes.Sample (ℕ → Ω)} {x y : Coordinates.Kinetic} {t u : ℝ}

theorem sandwiched_transport {H : Type*} [Ring H] {S T X : H}
    (h : S-T = S*X*T) (k : T-S = T*(-X)*S) (Y : H) :
    LinearFlow.Meter.transport T X (-(S*Y*S)) = -(T*Y*T) := by
  have he : (1-T*X)*S = T := by
    rw [mul_neg,neg_mul] at k
    rw [sub_mul,one_mul]
    have hk : T*X*S = S-T := by rw [← neg_sub T, k, neg_neg]
    rw [hk,sub_sub_cancel]
  have hf : S*(1-X*T) = T := by
    rw [mul_sub,mul_one,← mul_assoc,← h,sub_sub_cancel]
  rw [LinearFlow.Meter.transport,mul_neg,neg_mul,← mul_assoc,← mul_assoc,he,mul_assoc _ S,hf]

theorem charge_moved (h : Secure b t x K) (f : Secure b t y M)
    (U : (ℕ → Ω) → Operator) :
    LinearFlow.Meter.moved b t x (MotionData.charge (U:=U) (reaction b t x)) y = MotionData.charge (U:=U) (reaction b t y) := by
  funext z
  exact sandwiched_transport (resolvent_sub (h.solve z).1 (f.solve z).1)
    (by rw [neg_sub]; exact resolvent_sub (f.solve z).1 (h.solve z).1) (U z)

theorem charge_pin (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (Y U : (ℕ → Ω) → Operator) :
    pinChange b t x Y u (MotionData.charge (U:=U) (reaction b t (line x u))) =
      LinearFlow.Meter.moved b t x (Y+MotionData.charge (U:=U) (reaction b t x)) (line x u) := by
  rw [← charge_moved h.origin (h u hu) U]
  funext z
  simp only [pinChange,LinearFlow.Meter.moved,LinearFlow.Meter.transport,Pi.add_apply,add_mul,mul_add]

end Source
end Shot
end Gauge
end Critical.Shield.Method.Vary
