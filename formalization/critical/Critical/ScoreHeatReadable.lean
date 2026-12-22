import Critical.ScoreHeatCost
import Critical.TransitMomentUniform

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance heatReadableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β K B H : ℝ} {q r : Plan β} {m : Method q.setup} {v : Method r.setup}


open Alarm.OffBall

theorem HeatSource.clipping (s : HeatSource W φ m B H) (h : Clipping W φ H (B/2)) :
    Clipping W φ (crudePrice m+2) (B/2) := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [s.clip]) i.length_pos.le))⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem HeatSource.readable (s : HeatSource W φ m B H)
    (hB : 0 < B) (d : Alarm.Family m) (h : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hhalf : Clipping W φ H (B/2)) :
    Readable W φ m B := by
  obtain ⟨K,hw,hl⟩ := s.probes
  refine read_control_quarter W φ m hB d ?_ hT hh hδ hu zero_lt_one hw hl hg (s.clipping hhalf)
  obtain ⟨T,ht⟩ := h
  exact ⟨T,fun i hi h => (ht i hi h).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [s.rare]) i.length_pos.le))⟩

end Critical.Shield.Method.Vary.Gauge
