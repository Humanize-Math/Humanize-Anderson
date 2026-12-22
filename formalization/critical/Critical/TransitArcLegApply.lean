import Critical.TransitArcSpreadApply
import Critical.TransitArcLegScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def Evolves.rows (e : a.Evolves (reaction b t (line x u)) M)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N) (hs : ∀ᵐ z ∂ν₀, Symmetric (U z))
    (hk : 0 < κ) (hw : LegWindow κ ξ N)
    (hc : 0 ≤ K₀) (hd : 0 < D₀) (hK : K₀ ≤ legLimit ξ N) (hD : D₀ ≤ legLimit ξ N)
    (h₁ : ColumnRows W p a₀ b (line x u) (-x) (Real.sqrt N) K₀ D₀ κ)
    (h₂ : MotionRows W p a₀ (line x u) (-x) (pinChange b t x Y u U) σ K₀ D₀ κ)
    (h₃ : ThermalPairs (Seed.product P) a₀ p x u κ σ K₀ (pinChange b t x Y u U)) :
    PinMix ν₀ b t x Y u N ξ σ := by
  have hn' := zero_lt_one.trans_le hn
  have hp := packing_nonneg κ
  exact e.thermal h hu ht hσ hn hs (hw.price hc hd hK hD)
    (h₁.thermal h₂ h.origin.positive ht hk hd hc (Real.sqrt_pos.mpr hn') hσ)
    hk hσ (by positivity : 0 < 1+packing κ*K₀) (hw.test hc hσ hK)
    (h₃.cells h.origin.positive ht hk hσ hc)

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
