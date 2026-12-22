import Critical.TransitArcPinFlow
import Critical.TransitArcSpreadPin
import Critical.TransitArcWeightedThermal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpreadFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open RealAxis
variable {V₀ J₀ : Operator} {κ C Z : ℝ} {a₀ : HeatSymbol} {p : Seed.Cover (Real.sqrt t)}

def Evolves.compensate_thermal (e : a.Evolves (reaction b t (line x u)) M)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hs : ∀ᵐ z ∂ν₀, Symmetric (U z))
    (hv : SplitMoments ν₀ p b t x u (pinChange b t x Y u U) V₀ J₀ (Real.sqrt (N^ξ/N)) σ)
    (hk : 0 < κ) (hc : 0 ≤ C) (hz : 0 < Z) (hpaid : thermalFactor κ*C*Z ≤ N^ξ*σ)
    (hw : ThermalCells ν₀ a₀ p x u κ C Z (pinChange b t x Y u U)) :
    PinMix ν₀ b t x Y u N ξ σ := by
  have ht' := h.origin.positive
  refine e.compensate h hu hs (hv.variances (Real.sqrt_pos.mpr ht')
    (Real.sqrt_le_one.mpr ht) (Real.sqrt_nonneg _) hσ) ?_
  intro i j
  obtain ⟨f,hi,he,hf⟩ := hw.pin ht' ht h.origin.small hu hk hc hz i j
  exact ⟨f,hi,he.trans hpaid,hf⟩

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
