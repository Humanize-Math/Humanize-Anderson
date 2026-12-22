import Critical.MeterSharedMotion
import Critical.AnnulusRead
import Critical.AnnulusFlows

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
  {D : Set ℝ}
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
variable (d : MotionData g U)

namespace Annuli
variable {d} (a : d.Annuli) {v : (ℕ → Ω) → Operator}

/-- The two derivatives of the random potential are common to every
observation. They act on the scalar noise line and on the local copy. -/
structure Evolves (v : (ℕ → Ω) → Operator) (M : ℝ) : Prop where
  measured : StronglyMeasurable v
  derivative : AEStronglyMeasurable d.L ν₀
  crude : ∀ᵐ z ∂ν₀, ‖d.L z‖ ≤ M
  paths : ∀ᵐ t ∂d.ρ, ∀ p, ∀ hp : p ∈ d.b.active t,
    Nonempty ((a.charts.cell t p hp).Moves v d.L (d.b.h t p.2)) ∧
      ∀ᵐ x ∂gaussianReal 0 1, Nonempty ((a.charts.cell t p hp).Flow v d.L x)

theorem observe {F : (ℕ → Ω) → ℝ} {D : (ℕ → Ω) → Operator →L[ℝ] ℝ}
    (c : Sensor v F D) (e : a.Evolves v M) (hD : ∀ z, ‖D z‖ ≤ K)
    (hK : K*M ≤ a.K) : d.Read F D := by
  apply a.read
  have hh := c.functional e.measured e.derivative hD e.crude
  refine ⟨⟨hh.measurable,hh.bounded,hh.derivative,hh.upper.mono fun _ hz => hz.trans hK⟩,?_⟩
  filter_upwards [e.paths] with t ht
  intro p hp
  obtain ⟨⟨l⟩,hr⟩ := ht p hp
  exact ⟨l.shift c,Region.rotate_of_flow c e.measured hD hr⟩

end Annuli
end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
