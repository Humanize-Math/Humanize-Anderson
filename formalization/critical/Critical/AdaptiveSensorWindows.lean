import Critical.AdaptiveSensorEstimates
import Critical.TransitArcScalarAdaptiveWindows

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance adaptiveSensorWindowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

open Gauge Gauge.Board
variable {φ W}

theorem half_windows {α b β : ℝ} (p : Parameters α b β) (hT : TalentiSharpSobolev4) :
    HalfWindows φ W p := by
  filter_upwards [p.half_sensor_setup φ W,p.half_restart_cover φ W hT,
    seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hs hr he hpos
  intro l
  filter_upwards [calibrated_heat φ W p hT le_rfl hpos l,hr l] with n hc hr
  obtain ⟨hc,_,_,_,hp,_⟩ := hc
  obtain ⟨g⟩ := hc.family
  let m := p.heatCandidate φ W B l n
  let q := p.heatSeed φ W B
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.half.δ ≤ β/2 := hc.half_gap.le
  have hβ : β/2 ≤ 1/100000000 := by linarith only [p.tiny]
  have hg := gate_gauges m.half (show β/2 ≤ 10*q.half.δ from
    (half_le_self p.positive.le).trans hc.step) he
  have hn : Collar.normalized m.half := hc.basis.normalized
  exact ((hs l n).adaptive_windows hr (p.candidate_half_width φ W B l n) hp hpos g.half
    hn hT hh hδ hβ hg (by norm_num : (0:ℝ) < 1/100000) le_rfl).frequently

end Critical.Trajectory.Chart
