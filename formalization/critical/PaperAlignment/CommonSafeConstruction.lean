import PaperAlignment.CommonSafeRange
import PaperAlignment.CommonSafeAdaptive
import PaperAlignment.CommonSegmentConstruction

noncomputable section
namespace Critical.Trajectory.Chart

open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance commonSafeConstructionChartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))


open Method.MeanPath Method.Vary Alarm.Selection Gauge Gauge.Board
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem paper_safe_orbit_ranges {α b β ξ δ : ℝ} (p : Parameters α b β)
    (hξ : 0 < ξ) (hu : ξ ≤ 1/100000) (hd : δ < 1/200) (hd₀ : 0 ≤ δ) :
    ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop,
      ∀ C ≥ (0:ℝ), ∃ H : ℝ, ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → M ≤ 2*N →
        ∀ g : Gauge W φ (p.heatCandidate φ W B l n) B M,
          ∃ o : SafeOrbitRange g (-N/100) N J R δ ξ C, o.H = H := by
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W ht,
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hs hr he hpos l
  filter_upwards [calibrated_heat φ W p ht le_rfl hpos l,hr l] with n hc hr
  obtain ⟨hc,_⟩ := hc
  obtain ⟨family⟩ := hc.family
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hg := gate_gauges m hc.step he
  have hw := (hs l n).safe_adaptive_windows hr (p.candidate_full_width φ W B l n) hc.screens
    hpos family hc.basis.normalized ht hh hc.gap.le p.tiny hg hξ hu
  filter_upwards [hw,eventually_ge_atTop (0:ℝ)] with R hR h₀
  exact safe_orbit_ranges hR family p.tiny hpos h₀ hd hd₀ hξ (by linarith only [hu])

#print axioms paper_safe_orbit_ranges
end Critical.Trajectory.Chart
