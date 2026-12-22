import Critical.ScoreHeatScreens
import Critical.TransitSameMode
import Critical.StripGauge
import Critical.TransitArcFullWindow

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Shield
open scoped FixedMass NNReal
local instance fastSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {α b β : ℝ} {q : Seed.Plan β} (m : Method q.setup)

open Alarm.Selection

def FastSource (B : ℝ) : Prop :=
  (∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) ∧
  (∀ᶠ N in atTop, Nonempty (Gauge W φ m.half B N)) ∧
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, FullWindow W φ m B R T

theorem fast_source (p : Parameters α b β) (hT : TalentiSharpSobolev4) :
    ∀ᶠ B in atTop, ∀ l : Shield.Alarm.Direct.List, ∀ n : ℕ,
      FastSource φ W (p.heatCandidate φ W B l n) B := by
  let H := max 0 (p.completeCost φ)
  have hH : 0 ≤ H := le_max_left _ _
  filter_upwards [exists_large (β:=β) W φ,exists_large (β:=β/2) W φ,
    eventually_gt_atTop (0:ℝ),Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    Alarm.OffBall.clipping W φ hH] with B he he' hB h₀ hc
  intro l n
  let e := p.heatCandidate φ W B l n
  have hd : (p.heatSeed φ W B).δ = β/2 := rfl
  have h₁ : Alarm.OffBall.Clipping W φ (|e.badRate|+12) B := by
    have hh : HeatSource W φ e B H := (p.heatSources φ W B l n (le_max_right _ _)).1
    obtain ⟨T,ht⟩ := hc
    exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hh.clip,crudePrice_ge e]) i.length_pos.le))⟩
  have h₂ : Alarm.Family e :=
    Alarm.Selection.family (p.heatWidth_nonneg φ W B) l n (p.heatScheme φ W B)
  refine ⟨he _ e (by rw [hd]; linarith only [p.positive]), he' _ e.half ?_,
    full_windows W φ e h₂ (p.heatCandidate_ready φ W B l n).normalized
      (show 103 < e.H by change (103:ℝ) < 104; norm_num) hB (hd.le.trans (half_le_self p.positive.le)) p.tiny hT h₀ h₁⟩
  change β/2 ≤ 10*(p.heatSeed φ W B).δ
  rw [hd]
  linarith only [p.positive]

end Critical.Shield.Method.Vary.Gauge
