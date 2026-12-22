import Critical.AnnulusGridMotion
import Critical.AnnulusStrongGood

/-! Strong measurability on safe events for the actual finite motions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularSafeGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annularSafeGridSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularSafeGridBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise




variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}

theorem response_strong (e : Offsets W (h.channels j) b ρ A) {l : ℕ} (hl : l ≤ s.grid.k) :
    AEStronglyMeasurable (h.jointResponse (coord (j+1)) b ρ l)
      ((ν₀).restrict (h.safe l)) := by
  have hm : AEStronglyMeasurable (b.average ρ) ν₀ := e.measured.integral_prod_right'
  exact h.derivative_meas (coord (j+1)) hl hm

theorem GridMotion.strong {h : s.Room w} (d : h.GridMotion j Γ I) (ha : 1 ≤ A)
    {l : ℕ} (hl : l ≤ s.grid.k) :
    AEStronglyMeasurable (d.response l) ((ν₀).restrict (h.safe l)) :=
  h.response_strong (d.offsets ha) hl

end Room
end Gauge
end Critical.Shield.Method.Vary

