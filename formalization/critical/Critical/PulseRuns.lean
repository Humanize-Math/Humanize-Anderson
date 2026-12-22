import Critical.TransitPulseResult
import Critical.SweepSections
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance pulseRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {κ : ℝ}

/-- The same large scales and measuring rules must realize the trajectory and the
last comparison. Keeping that comparison as a parameter permits a new rule for fixing
the terminal radius without changing the earlier tests. -/
def PulseRunsWith (B κ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/100000000 ∧ ∃ M > 0, ∃ d₀ > 0, ∃ F ≥ 0,
        ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
          OuterPulseTests W φ m B J R N C θ M hu d₀ F K₁ K₂ K₃) ∧
      finish J R (observe W φ m B J R a)

/-- Only one measuring family is selected. Its last comparisons use the same
two readings throughout each measured interval. -/
def PulseSectionRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  PulseRunsWith φ W d s m B κ hu (fun J R r => Batch.SectionControl W φ m B J R r κ)

open Alarm.Selection

def PulseSectionMotionEstimates {α b β : ℝ} (p : Parameters α b β) (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    PulseSectionRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n) B κ p.tiny

variable {φ W d s m} {finish : ℝ → ℝ → Rules → Prop}

theorem PulseRunsWith.harmonic {hu : d.s.β ≤ 1/100000000}
    (h : PulseRunsWith φ W d s m B κ hu finish)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hmv : Alarm.MovingProbes m)
    (hp : m.Profiles)
    (hact : ∀ᶠ R in atTop, ∀ᶠ J in atTop, VisiblePulses W φ m B J R)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    {K₀ K₁ K₂ : ℝ} (hsource : ∀ c, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A,
      Gauge.Board.SweepStages s K₀ K₁ K₂ c)
    (htrip : ∀ᶠ R in atTop, ∀ᶠ J in atTop, Gauge.PaddedTriple W φ m B J R) :
    HarmonicRunsWith φ W d s m B κ hu finish := by
  refine (h.and_eventually ((eventually_ge_atTop (1:ℝ)).and (hact.and (hcov.and htrip)))).mono ?_
  rintro R ⟨⟨h₁,h₂⟩,hR,ha,hr,ht⟩
  refine ⟨h₁,(h₂.and_eventually ((eventually_gt_atTop (0:ℝ)).and (ha.and (hr.and ht)))).mono ?_⟩
  rintro J ⟨hJ,hj,ha',hv,ht'⟩ Kₓ δ₀ hδ
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,c₀,hc₀,F₀,hF₀,hb⟩,hs⟩ :=
    hJ (max Kₓ Tangent.Reading.charge) δ₀ hδ
  refine ⟨C,K,δ,c,hk,hd,hc,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',
    hd',hd₀,hr,hr',⟨θ,ht,by linarith only [hθ],M,hM,?_⟩,hs⟩
  filter_upwards [hb K₀ K₁ K₂,hv,pulse_to_cells W φ m J R C hu hj hR hclip hmv hp ha' ht' hc₀ hF₀ hsource] with N hb' hv' hf
  exact hf hθ ((le_max_right _ _).trans hC) hv' hb'

theorem PulseRunsWith.calibrated {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : PulseRunsWith φ W d s m B κ hu finish) (hc : Calibrated φ W d s m B H)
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
  exact h.harmonic (h₀.clipping hhalf) g.moving g.profiles
    (Gauge.Board.pulse_activity W φ m hB g hT hh hc.gap.le hu h₃) hs hh'
    (Gauge.padded_triple W φ m hB g h₁ hT hh hc.gap.le hu h₃ hg hg₂)


end Critical.Trajectory.Chart

