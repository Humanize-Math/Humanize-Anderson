import Critical.TangentFlowSpaceCompensated
import Critical.TangentFlowSpaceAccept

/-! Calibration leaves the tested symbol and its velocity unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable {d : MotionData g U} {v : (ℕ → Ω) → Operator} {F G : (ℕ → Ω) → ℂ} {D E : (ℕ → Ω) → Operator →L[ℝ] ℂ}

open Cubic
open Cubic.Warm
variable {X Y : Tap → Slot (ℕ → Ω)} {c : ℂ} {t C b H : ℝ} 

def AtProbes (P : ProbabilityMeasure Ω) (U v : (ℕ → Ω) → Operator)
    (c : ℂ) (X Y : Tap → Slot (ℕ → Ω)) :=
  ∀ L : Tap, Compensated (P:=P) U v c (X L) (Y L)

namespace AtProbes
variable (h : AtProbes P U v c X Y) (ht : d.Transports v)
include h

theorem ordinary : spatialValue ν₀ X = spatialValue ν₀ Y := by
  funext z
  exact congrArg (avg ν₀) (h (Cubic.Warm.sample z)).value

include ht

theorem differentiated : spatialMean ν₀ X = spatialMean ν₀ Y := by
  funext z
  exact ((h (Cubic.Warm.sample z)).correct ht).2

theorem combined : duo ν₀ X X = duo ν₀ Y Y := by
  funext z
  exact (h (Cubic.Warm.sample z.1)).second ht (h (Cubic.Warm.sample z.2))

theorem fees (hy : Costs ν₀ Y t C b H) : Costs ν₀ X t C b H := by
  have h₀ (a) := (h a).value
  have h₁ (a) := ((h a).correct ht).2
  have h₂ (a b) := (h a).second ht (h b)
  have h₃ (a b c) := (h a).third ht (h b) (h c)
  have h₄ (a b c x) := (h a).fourth ht (h b) (h c) (h x)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [h₀] using hy.first
  · simpa only [h₁] using hy.first'
  · simpa only [h₀] using hy.second
  · simpa only [h₂] using hy.second'
  · simpa only [h₀] using hy.third
  · simpa only [h₃] using hy.third'
  · simpa only [h₄] using hy.fourth'

theorem prices (hy : Valid ν₀ Y t b H C) (hb : 0 ≤ b) (hh : 0 ≤ H) :
    Costs ν₀ X t C b H ∧
    charge₂ ν₀ X t ≤ t*(C*b*H/4000257) ∧
    2048000000*(meanWeight t (spatialValue ν₀ X) * Cubic.Warm.amount ν₀ X t) ≤ C*b*H/4000257 := by
  obtain ⟨hc,ha,hk⟩ := hy.costs hb hh
  refine ⟨h.fees ht hc,?_,?_⟩
  · rwa [charge₂,h.combined ht]
  · rwa [h.ordinary,Cubic.Warm.amount,h.differentiated ht]

end AtProbes
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
