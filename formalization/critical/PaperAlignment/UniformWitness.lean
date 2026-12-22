import PaperAlignment.SecantBase
import PaperAlignment.UniformCalibration
import PaperAlignment.TargetUnique

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance uniformWitnessFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {φ W u d s}


variable {β : ℝ} {a : Seed.Plan β} {m : Method a.setup}



theorem uniform_witness {δ ξ : ℝ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Parameters α ρ β) (hξ : 0 < ξ) (hu : ξ ≤ 1/100000) (hd : δ < 1/200) (hd₀ : 0 ≤ δ) :
    ∀ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
      β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧ 0 < B ∧
        Collar.normalized m ∧ Alarm.OffBall.Clipping W φ 64 B ∧
        Alarm.OffBall.Clipping W φ (|m.badRate|+12) B ∧
        ClockFamily W φ m B ∧ Gauge.MeasuredSecants W φ m B ∧ Gauge.SecantFamilies W φ m B p.tiny ∧
        FreeFamily W φ m B ∧
        (∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧
           ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, v.ChordStrip J R A T) ∧
        Gauge.SafeOrbitWindows W φ m B δ ξ ∧
        ∀ᶠ R in atTop, Gauge.RawJumpRates W φ m B R ∧ Gauge.Board.ConstantTrialRates W φ m B R := by
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  filter_upwards [hc',eventually_gt_atTop (0:ℝ), Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    Alarm.OffBall.clipping W φ hH,uniform_calibration φ W p hξ hu hd hd₀,
    Gauge.prepared_secants W φ p.tiny] with B hhalf hb hl h₂ ho hs
  obtain ⟨n,⟨hc,h₀,_⟩,horbit,hw⟩ := ((calibrated_heat φ W p hT hprice hb l).and (ho l)).exists
  obtain ⟨g⟩ := hc.family
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hr : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    have hh' := Gauge.crudePrice_ge (p.heatCandidate φ W B l n)
    obtain ⟨T,ht⟩ := h₂
    unfold m
    exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [h₀.clip,hh']) i.length_pos.le))⟩
  have hfree := Gauge.free_levels (h₀.clipping hhalf)
    (Gauge.cores g hh hb hc.gap.le p.tiny hT hc.screens)
  have hc₀ := clock_family (W:=W) (φ:=φ) g hh hb hc.gap.le p.tiny
  have hms := Gauge.measured_secants g hc.basis.normalized hh hb hc.gap.le p.tiny hl hr hc₀
    (hs _ m g hh hc.step hc.gap.le hc.basis.normalized hb hl hr hc₀)
  have hfs := Gauge.secant_families g hc.basis.normalized hh hb hc.gap.le p.tiny hl hr hfree
  have hs₀ := Gauge.target_strips W φ m g hc.basis.normalized hh hb
    (hc.gap.le.trans (show β ≤ 2*β by linarith only [p.positive])) p.tiny hl hr
  exact ⟨p.heatSeed φ W B,m,hc.step,hc.gap.le,hc.family,hh,hb,hc.basis.normalized,hl,hr,hc₀,hms,hfs,hfree,hs₀,horbit,hw⟩

end Critical.Trajectory.Chart
