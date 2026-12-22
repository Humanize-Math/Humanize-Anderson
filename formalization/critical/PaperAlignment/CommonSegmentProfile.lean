import PaperAlignment.CommonSegmentInitial
import PaperAlignment.CommonSegmentTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentProfileInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}
open LinearFlow
variable {a m₀ : Coordinates.Kinetic} {t r H C R Z ξ D₀ N₀ : ℝ} {b : ℝ → State}

theorem chart_profile (j : ℕ) (b : ℝ → State)
    (hb : Meter.Regular (s.chartStage j ∘ b) t a M H C) (hr : r ∈ Ioo (0:ℝ) 1)
    (L : Coordinates.Kinetic) (σ : ℝ) :
    Meter.primary (Seed.product P : Measure (ℕ → Ω)) (s.gridPhase j (b r)) t a =
      Meter.primary (supply P) (s.chartStage j (b r)) t a ∧
    Meter.velocity (Seed.product P : Measure (ℕ → Ω)) (s.gridPhase j (b r)) t a L
        (Meter.pulse (s.gridPhase j ∘ b) t a r) σ =
      Meter.velocity (supply P) (s.chartStage j (b r)) t a L
        (Meter.pulse (s.chartStage j ∘ b) t a r) σ :=
  (s.curve_restored j b).profile (s.curve_full j b) (s.segment_tape_law j)
    (s.chart_surjective j) hb hr L σ

#print axioms chart_profile
end Gauge
end Critical.Shield.Method.Vary
