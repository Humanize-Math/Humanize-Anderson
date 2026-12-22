import Critical.TransitArcPinRule
import Critical.TransitArcPinMix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace MotionData
variable (d : MotionData g U)

namespace Annuli
variable {d} {a : d.Annuli} {v : (ℕ → Ω) → Operator}


open LinearFlow.Meter
variable {b : Modes.Sample (ℕ → Ω)} {x : Coordinates.Kinetic} {t u : ℝ}



variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}

def Evolves.compensate (e : a.Evolves (reaction b t (line x u)) M)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ z ∂ν₀, Symmetric (U z))
    (hv : PinVariances ν₀ b t x u (pinChange b t x Y u U) (Real.sqrt (N^ξ/N)) σ)
    (hw : ∀ i j, ∃ f : (ℕ → Ω) → ℝ, Integrable f ν₀ ∧ (∫ z, f z ∂ν₀) ≤ N^ξ*σ ∧
      ∀ᵐ z ∂ν₀, PinMeasured t x u i j (pinChange b t x Y u U z) (f z)) :
    PinMix ν₀ b t x Y u N ξ σ :=
  ⟨U,e.pin h hu hs,e.pin_cov h hu hs,hv,hw⟩

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
