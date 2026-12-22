import Critical.AdaptiveSensorEstimates
import Critical.TransitBoardSupply
import Critical.TransitBoardRawAll

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance adaptiveRawBoardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem half_raw_tests {α b β : ℝ} (p : Parameters α b β) (hT : TalentiSharpSobolev4) (κ : ℝ)
    (hjump : ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop,
      ∀ᶠ R in atTop, Gauge.RawJumpRates W φ (p.heatCandidate φ W B l n).half B R) :
    ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop,
      ∃ᶠ R in atTop, Gauge.RawTests W φ (p.heatCandidate φ W B l n) B R κ := by
  filter_upwards [p.half_sensor_setup φ W,p.half_restart_cover φ W hT,
    seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ),hjump] with B hs hr he hpos hjump
  intro l
  filter_upwards [calibrated_heat φ W p hT le_rfl hpos l,hr l,hjump l] with n hc hr hj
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
  have hraw := (hs l n).raw_supply hr (p.candidate_half_width φ W B l n) hp hpos g.half
    hn hT hh hδ hβ hg
  have htwice := (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop).const_mul_atTop
    (show (0:ℝ) < 2 by norm_num)
  apply Filter.Eventually.frequently
  filter_upwards [htwice.eventually hraw,htwice.eventually hj,
    eventually_ge_atTop (0:ℝ)] with R ht hj hR
  exact Gauge.raw_tests hβ hR ht hj

end Critical.Trajectory.Chart
