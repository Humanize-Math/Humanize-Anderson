import Critical.MarkedRuns
import Critical.PathHarmonicMotion

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance markedRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)


open Alarm.Selection

def MarkedEstimates {α b β γ : ℝ} (p : Parameters α b β) (e : Parameters α b γ)
    (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, Seed.OffNodes γ γ B →
    ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop, ∃ l' : Alarm.Direct.List, ∃ n' : ℕ,
      MarkedRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n)
        (e.heatCandidate φ W B l' n') B κ p.tiny

variable {φ W d s m e}

theorem MarkedRuns.calibrated_channels {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : MarkedRuns φ W d s m e B κ hu) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H)
    (hi : Gauge.IndexedChannels W φ m B) (hi₁ : Gauge.IndexedChannels W φ m.half B)
    (hi₂ : Gauge.IndexedChannels W φ m.half.half B) :
    HarmonicRuns φ W d s m e B κ hu := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hs := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have hg := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed
  have hg₂ := gate_gauges m.half.half (show d.s.β/2/2 ≤ 10*s.half.half.δ by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed₂
  exact h.harmonic (h₀.clipping hhalf) g.moving hs
    (Gauge.triple_from_channels W φ m hB g h₁ hT hh hc.gap.le hu h₃ hg hg₂ hi hi₁ hi₂)

theorem MarkedEstimates.from_channels {α b β γ κ : ℝ} {p : Parameters α b β}
    {e : Parameters α b γ} (h : MarkedEstimates φ W p e κ)
    (hT : TalentiSharpSobolev4)
    (hi : ∀ {β : ℝ} {q : Seed.Plan β} (m : Method q.setup) (B : ℝ), Gauge.IndexedChannels W φ m B) :
    HarmonicEstimates φ W p e κ := by
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hh : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  filter_upwards [h,hh,seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    Gauge.exists_large (β := p.readout.s.β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hB hhalf hseed hseed₂ h₁ h₃ hb hoff
  obtain ⟨l,hl⟩ := hB hoff
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT hprice hb l)).mono ?_⟩
  rintro n ⟨⟨l',n',hr⟩,hc,h₀,_⟩
  exact ⟨l',n',hr.calibrated_channels hc hb hT h₁ hhalf (h₃ _ _ hc.step) hseed hseed₂ h₀ (hi _ _) (hi _ _) (hi _ _)⟩

end Critical.Trajectory.Chart
