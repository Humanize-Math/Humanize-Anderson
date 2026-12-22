import Critical.TransitSensorWindow


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatPreparedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

/-- All estimates intrinsic to the fixed samples, independent of the
observation center, tangent direction and noise motion. -/
abbrev PreparedWindow (s : Gauge W φ m B A) (d n : ℕ) (b K η C ε D κ : ℝ)
    (l : ℕ) := FrozenWindow s d n b K η C ε D κ l

theorem prepare_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    Alarm.Family m →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d n : ℕ, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A),
      ∃ (ε D κ : ℝ) (l : ℕ), 0 ≤ ε ∧ PreparedWindow s d n b K η C ε D κ l := by
  obtain ⟨L,hL⟩ := frozen_window W φ q.setup.pos B hb K hη
  exact ⟨L,hL (q:=q) rfl⟩

end Gauge
end Critical.Shield.Method.Vary
