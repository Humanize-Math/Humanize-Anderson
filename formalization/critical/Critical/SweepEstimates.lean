import Critical.TransitSweepResult
import Critical.SweepSections
import Critical.PathHarmonicMotion

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance sweepEstimatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {φ W d s m e}

variable {finish : ℝ → ℝ → Rules → Prop}

theorem SweepRunsWith.harmonic {hu : d.s.β ≤ 1/100000000}
    (h : SweepRunsWith φ W d s m B κ hu finish)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hmv : Alarm.MovingProbes m)
    (hp : m.Profiles)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    {K₀ K₁ K₂ : ℝ} (hsource : ∀ c, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A,
      Gauge.Board.SweepStages s K₀ K₁ K₂ c)
    (htrip : ∀ᶠ R in atTop, ∀ᶠ J in atTop, Gauge.PaddedTriple W φ m B J R) :
    HarmonicRunsWith φ W d s m B κ hu finish := by
  refine (h.and_eventually ((eventually_ge_atTop (1:ℝ)).and (hcov.and htrip))).mono ?_
  rintro R ⟨⟨h₁,h₂⟩,hR,hr,ht⟩
  refine ⟨h₁,(h₂.and_eventually ((eventually_gt_atTop (0:ℝ)).and (hr.and ht))).mono ?_⟩
  rintro J ⟨hJ,hj,hv,ht'⟩ Kₓ δ₀ hδ
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,c₀,hc₀,F₀,hF₀,hb⟩,hs⟩ :=
    hJ (max Kₓ Tangent.Reading.charge) δ₀ hδ
  refine ⟨C,K,δ,c,hk,hd,hc,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',
    hd',hd₀,hr,hr',⟨θ,ht,by linarith only [hθ],M,hM,?_⟩,hs⟩
  filter_upwards [hb K₀ K₁ K₂,hv,sweep_to_cells W φ m J R C hu hj hR hclip hmv hp ht' hc₀ hF₀ hsource] with N hb' hv' hf
  exact hf hθ ((le_max_right _ _).trans hC) hv' hb'

theorem SweepRunsWith.calibrated {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : SweepRunsWith φ W d s m B κ hu finish) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H)
    (h₁' : Gauge.HeatSource W φ m.half B H)
    (h₂' : Gauge.HeatSource W φ m.half.half B H) :
    HarmonicRunsWith φ W d s m B κ hu finish := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hs := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have hg := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed
  have hg₂ := gate_gauges m.half.half (show d.s.β/2/2 ≤ 10*s.half.half.δ by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed₂
  obtain ⟨K₀,hK₀⟩ := Gauge.Slice.warm_stages h₀ g
  obtain ⟨K₁,hK₁⟩ := Gauge.Slice.warm_stages h₁' g.half
  obtain ⟨K₂,hK₂⟩ := Gauge.Slice.warm_stages h₂' g.half.half
  have hh' : ∀ c, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A,
      Gauge.Board.SweepStages s K₀ K₁ K₂ c := by
    intro c
    filter_upwards [hK₀ c,hK₁ c,hK₂ c] with A h₀ h₁ h₂ s
    exact ⟨h₀ s,h₁,h₂⟩
  exact h.harmonic (h₀.clipping hhalf) g.moving g.profiles hs hh'
    (Gauge.padded_triple W φ m hB g h₁ hT hh hc.gap.le hu h₃ hg hg₂)

theorem SweepRuns.harmonic {hu : d.s.β ≤ 1/100000000}
    (h : SweepRuns φ W d s m e B κ hu)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hmv : Alarm.MovingProbes m)
    (hp : m.Profiles)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    {K₀ K₁ K₂ : ℝ} (hsource : ∀ c, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A,
      Gauge.Board.SweepStages s K₀ K₁ K₂ c)
    (htrip : ∀ᶠ R in atTop, ∀ᶠ J in atTop, Gauge.PaddedTriple W φ m B J R) :
    HarmonicRuns φ W d s m e B κ hu :=
  SweepRunsWith.harmonic (finish:=fun J R r => Batch.StripControl W φ m e B J R r κ)
    h hclip hmv hp hcov hsource htrip

theorem SweepRuns.calibrated {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : SweepRuns φ W d s m e B κ hu) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H)
    (h₁' : Gauge.HeatSource W φ m.half B H)
    (h₂' : Gauge.HeatSource W φ m.half.half B H) :
    HarmonicRuns φ W d s m e B κ hu :=
  SweepRunsWith.calibrated (finish:=fun J R r => Batch.StripControl W φ m e B J R r κ)
    h hc hB hT h₁ hhalf h₃ hseed hseed₂ h₀ h₁' h₂'

theorem SweepEstimates.harmonic {α b β γ κ : ℝ} {p : Parameters α b β}
    {e : Parameters α b γ} (h : SweepEstimates φ W p e κ)
    (hT : TalentiSharpSobolev4) :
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
  rintro n ⟨⟨l',n',hr⟩,hc,h₀,h₁',h₂',_⟩
  exact ⟨l',n',hr.calibrated hc hb hT h₁ hhalf (h₃ _ _ hc.step) hseed hseed₂ h₀ h₁' h₂'⟩

end Critical.Trajectory.Chart
