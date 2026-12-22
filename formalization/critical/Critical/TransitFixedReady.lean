import Critical.TransitSensorWindow
import Critical.TransitHeatUniformWidth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedWidthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat Critical.Shield.Frozen


def frozenWidth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) :=
  (frozen_window W φ q.setup.pos B hb K (Room.heatReserve_pos m).le).choose

theorem frozen_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) :
    frozenWidth W φ m B hb K ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    Alarm.Family m →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d n : ℕ, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A),
      ∃ (ε D κ : ℝ) (l : ℕ), 0 ≤ ε ∧ FrozenWindow s d n b K (Room.heatReserve m) C ε D κ l :=
  (frozen_window W φ q.setup.pos B hb K (Room.heatReserve_pos m).le).choose_spec
    (q := q) rfl

end Gauge
end Critical.Shield.Method.Vary
