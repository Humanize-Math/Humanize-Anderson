import Critical.AdaptiveRawComplete
import PaperAlignment.CommonSafeSupply
import PaperAlignment.CommonSafePaper

noncomputable section
namespace Critical.Trajectory.Chart

open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance secantRawCalibrationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))


open Method.MeanPath Method.Vary Alarm.Selection Gauge Gauge.Board
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem secant_calibration {α b β ξ δ : ℝ} (p : Parameters α b β)
    (hξ : 0 < ξ) (hu : ξ ≤ 1/100000) (hd : δ < 1/200) (hd₀ : 0 ≤ δ) :
    ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop,
      let m := p.heatCandidate φ W B l n
      SafeOrbitWindows W φ m B δ ξ ∧
        ∀ᶠ R in atTop, RawJumpRates W φ m B R ∧ Board.SafeRawTrialRates W φ m B R := by
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [paper_safe_orbit_ranges φ W p hξ hu hd hd₀,p.sensorSetup φ W,p.restart_cover φ W ht,
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B ho hs hr he hpos l
  filter_upwards [calibrated_heat φ W p ht le_rfl hpos l,hr l,ho l] with n hc hr hor
  obtain ⟨hc,_⟩ := hc
  obtain ⟨family⟩ := hc.family
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hg := gate_gauges m hc.step he
  have hw := p.candidate_full_width φ W B l n
  have hnorm := hc.basis.normalized
  have htrial := (hs l n).safe_raw_supply hr hw hc.screens hpos family hnorm ht hh hc.gap.le p.tiny hg
  have hv : DecisionJets W φ m B := sensor_jets W φ m B
  have hs₀ := (hs l n).raw_switches hw hc.screens hpos family hnorm ht hh hc.gap.le p.tiny hg hv
  have hj := (hs l n).raw_gate hc.screens hpos family ht hh hc.gap.le p.tiny
    (Gauge.jump_slope_laws W φ m B p.tiny family.profiles) hs₀
  exact ⟨hor,hj.and htrial⟩

end Critical.Trajectory.Chart
