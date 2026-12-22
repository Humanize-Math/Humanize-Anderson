import PaperAlignment.CommonSegmentProjection

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentRestoreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem chart_restore (j : ℕ) (b : ℝ → State)
    (hb : Meter.Regular (s.chartStage j ∘ b) t a M H C) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : Meter.SegmentSafe ((s.chartStage j ∘ b) r) t a m₀ R)
    (h : Meter.SegmentCumulants (Seed.product P : Measure (ℕ → Ω)) D₀ N₀ Z ξ t a m₀
      ((s.gridPhase j ∘ b) r) (Meter.pulse (s.gridPhase j ∘ b) t a r)) :
    Meter.SegmentCumulants (supply P) D₀ N₀ Z ξ t a m₀ ((s.chartStage j ∘ b) r)
      (Meter.pulse (s.chartStage j ∘ b) t a r) :=
  (s.curve_restored j b).transfer (r := r) (m := m₀) (s.curve_full j b) (s.segment_tape_law j)
    (s.chart_surjective j) hb hr hs h

#print axioms chart_restore
end Gauge
end Critical.Shield.Method.Vary
