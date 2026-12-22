import PaperAlignment.CommonSegmentProfile

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentProjectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 250000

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

theorem chart_restore_bands (j : ℕ) (b : ℝ → State) {α γ : ℝ}
    (hb : Meter.Regular (s.chartStage j ∘ b) t a M H C) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : Meter.SegmentSafe ((s.chartStage j ∘ b) r) t a m₀ R) (hn : 0 < N₀)
    (h : Meter.SegmentBandBounds (Seed.product P : Measure (ℕ → Ω))
      ((s.gridPhase j ∘ b) r) t a m₀ (Meter.pulse (s.gridPhase j ∘ b) t a r) N₀ α γ) :
    Meter.SegmentBandBounds (supply P) ((s.chartStage j ∘ b) r) t a m₀
      (Meter.pulse (s.chartStage j ∘ b) t a r) N₀ α γ := by
  letI : IsProbabilityMeasure (Seed.product P : Measure (ℕ → Ω)) := (Seed.product P).property
  exact (s.curve_restored j b).transfer_bands (r := r) (m := m₀) (s.curve_full j b) (s.segment_tape_law j)
    (s.chart_surjective j) hb hr hs (s.chart_measurable j) hn h

#print axioms chart_restore_bands
end Gauge
end Critical.Shield.Method.Vary
