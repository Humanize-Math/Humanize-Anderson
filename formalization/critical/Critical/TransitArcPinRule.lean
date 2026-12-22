import Critical.TransitArcPinOrigin
import Critical.TransitArcPinPacket

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinOriginInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem Evolves.pin_cov (e : a.Evolves (reaction b t (line x u)) M)
    (h : LinearFlow.Meter.Safe b t x K) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ z ∂ν₀, Symmetric (U z)) :
    cov ν₀ (ordinary b t (line x u) 0) (fun z => pinColumn b t x u U z 0) +
      cov ν₀ (LinearFlow.Meter.energy b t x u 0) (pinEntry t x u U 0) = 0 := by
  let p := refSum t (line x u) 0
  let ℓ := p^2 • Lens.Annular.entry e₀
  let C := connector t x u
  let R := reaction b t (line x u)
  have he : LinearFlow.Meter.energy b t x u 0 = fun z => ℓ (R z*C*R z) :=
    funext fun z => pin_energy_zero h hu z
  have hh : (fun z => pinColumn b t x u U z 0) =ᵐ[ν₀]
      (fun z => ℓ (U z*C*R z + R z*C*U z)) :=
    hs.mono fun z hz => pin_column_zero h hu hz
  rw [pin_cov_eq hh,he]
  exact e.packet_rule (fun z => ((h u hu).solve z).2) (h u hu).amount.le ℓ C p

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
