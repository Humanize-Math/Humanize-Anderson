import Critical.TransitArcLegGridReader

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegClipInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Lens.Annular LinearFlow.Meter Shield.Alarm.OffBall

variable {R : (ℕ → Ω) → Operator}

theorem compact_reader (r : KernelReader W R) (hc : ∀ z, IsCompactOperator (R z)) :
    ∃ T : localNoise univ → Operator, StronglyMeasurable T ∧
      (∀ u, IsCompactOperator (T u)) ∧ ∀ᵐ z ∂ν₀, T (rawRead W univ z) = R z := by
  let S := {M : Operator | IsCompactOperator M}
  have hs : IsClosed S := isClosed_setOf_isCompactOperator
  have hm := hs.measurableSet.preimage r.read.measurable
  refine ⟨(r.T ⁻¹' S).indicator r.T,r.read.indicator hm,?_,?_⟩
  · intro u
    by_cases hu : u ∈ r.T ⁻¹' S
    · rw [indicator_of_mem hu]
      exact hu
    rw [indicator_of_not_mem hu]
    exact isCompactOperator_zero
  filter_upwards [r.law] with z hz
  have he : rawRead W univ z ∈ r.T ⁻¹' S := by
    rw [mem_preimage,hz]
    exact hc z
  rw [indicator_of_mem he,hz]

end Gauge
end Critical.Shield.Method.Vary
