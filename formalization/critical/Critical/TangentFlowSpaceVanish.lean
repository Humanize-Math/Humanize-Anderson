import Critical.AnnulusTransport

/-! Large Fourier tests need centering but not uniform derivative prices. -/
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


variable {d} {v : (ℕ → Ω) → Operator} {F : (ℕ → Ω) → ℝ} {D : (ℕ → Ω) → Operator →L[ℝ] ℝ}

theorem Annuli.Evolves.vanish {a : d.Annuli}
    (e : a.Evolves v M) (c : Sensor v F D) (hD : ∀ z, ‖D z‖ ≤ K) :
    Integrable (fun z => D z (U z)) ν₀ ∧ (∫ z, D z (U z) ∂ν₀) = 0 := by
  have hh := c.functional e.measured e.derivative hD e.crude
  rw [d.eq]
  refine d.b.admissible (a.charts.usable hh ?_)
  filter_upwards [e.paths] with t ht
  intro p hp
  obtain ⟨⟨l⟩,hr⟩ := ht p hp
  exact ⟨l.shift c,Region.rotate_of_flow c e.measured hD hr⟩

theorem Transports.vanish (p : d.Transports v)
    (c : Sensor v F D) (hD : ∀ z, ‖D z‖ ≤ K) :
    Integrable (fun z => D z (sandwich (v z) (U z))) ν₀ ∧
      (∫ z, D z (sandwich (v z) (U z)) ∂ν₀) = 0 := by
  obtain ⟨_,_,e⟩ := p
  exact e.vanish c hD

end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
