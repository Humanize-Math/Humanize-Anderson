import Critical.TransitArcSpreadFlow
import Critical.TransitArcSpreadLegs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpreadApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {K₀ D₀ κ₀ : ℝ}

def Evolves.thermal (e : a.Evolves (reaction b t (line x u)) M)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N) (hs : ∀ᵐ z ∂ν₀, Symmetric (U z))
    (hcost : LegPrices K₀ D₀ κ₀ (Real.sqrt (N^ξ)))
    (hv : ThermalLegs (Seed.product P) a₀ p b x u (pinChange b t x Y u U)
      (Real.sqrt N) σ K₀ D₀ κ₀)
    (hk : 0 < κ) (hc : 0 ≤ C) (hz : 0 < Z) (hpaid : thermalFactor κ*C*Z ≤ N^ξ*σ)
    (hw : ThermalCells ν₀ a₀ p x u κ C Z (pinChange b t x Y u U)) :
    PinMix ν₀ b t x Y u N ξ σ := by
  have hn' := zero_lt_one.trans_le hn
  have hh := hv.moments hcost h.origin.positive ht h.origin.small hu
    (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hn) hσ
  rw [← Real.sqrt_div (by positivity)] at hh
  exact e.compensate_thermal h hu ht hσ hs hh hk hc hz hpaid hw

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
