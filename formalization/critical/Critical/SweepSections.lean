import Critical.SweepRuns
import Critical.TransitArcSectionControl

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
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

def HarmonicRunsWith (B κ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/400000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        OuterCellTests W φ m B J R N C θ M hu) ∧
      finish J R (observe W φ m B J R a)

def SensorRunsWith (B κ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.SurveyTests W φ m B R κ ∧ ∃ᶠ J in atTop, ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ f : ℕ, 2 ≤ f ∧ ∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        FlightTests W φ m B J R N C θ M hu f b) ∧
      finish J R (observe W φ m B J R a)

/-- Only one measuring family is selected. Its last comparisons use the same
two readings throughout each measured interval. -/
def SectionRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  SweepRunsWith φ W d s m B κ hu (fun J R r => Batch.SectionControl W φ m B J R r κ)

open Alarm.Selection

def SectionMotionEstimates {α b β : ℝ} (p : Parameters α b β) (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    SectionRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n) B κ p.tiny

variable {φ W d s m} {finish : ℝ → ℝ → Rules → Prop}

theorem HarmonicRunsWith.sensor {hu : d.s.β ≤ 1/100000000}
    (h : HarmonicRunsWith φ W d s m B κ hu finish) (g : Alarm.Family m)
    (hgauge : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (he : ∀ R, ∀ᶠ J in atTop, ∀ᶠ A in atTop, Gauge.EdgeRange W φ m.half B J R A) :
    SensorRunsWith φ W d s m B κ hu finish := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  refine (h.and_eventually hfield).mono ?_
  rintro R ⟨⟨hb,hR⟩,hs⟩
  refine ⟨hb.survey hu (he R),(hR.and_eventually hs).mono ?_⟩
  rintro J ⟨hJ,hf⟩ b _ K₀ δ₀ hδ
  obtain ⟨D,_,hD⟩ := Gauge.flight_rates W φ m g.profiles B J hu
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,hb'⟩,hw⟩ :=
    hJ (max K₀ (max (max C₀ 24) D)) δ₀ hδ
  refine ⟨C,K,δ,c,hk,hd,hc,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',
    hd',hd₀,hr,hr',⟨2,le_rfl,θ,ht,by linarith only [hθ],M,hM,?_⟩,hw⟩
  obtain ⟨⟨hC₀,h₂₄⟩,hd₃⟩ := show (C₀ ≤ C ∧ 24 ≤ C) ∧ D ≤ C by
    simpa only [max_le_iff] using ((le_max_right _ _).trans hC)
  have hs := Gauge.slope_ready W φ m J hu h₂₄ (h₀ C hC₀ J) hf g.profiles
  filter_upwards [flights_of_cells W φ m B C (by linarith only [h₂₄]) R hgauge 2 b g.moving,
    hs,hf,hD hd₃,hb'] with N hh hS hF hL hT
  exact hh hθ (hL hF) hS hT

theorem SensorRunsWith.flight {hu : d.s.β ≤ 1/100000000}
    (h : SensorRunsWith φ W d s m B κ hu finish)
    (hfinish : ∀ J R r, finish J R r → Gauge.SurveyTests W φ m B R κ →
      Batch.StripTests W φ m B J R r) :
    FlightRuns φ W d s m B hu := by
  apply h.mono
  rintro R ⟨hm,hR⟩
  apply hR.mono
  intro J hJ b hb K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,h₀,h₁,h₂,hC,hK,hK',hd,hd',hc,hc',hf,hs⟩ := hJ b hb K₀ δ₀ hδ
  exact ⟨C,K,δ,c,h₀,h₁,h₂,hC,hK,hK',hd,hd',hc,hc',hf,hfinish J R _ hs hm⟩

theorem HarmonicRunsWith.calibrated {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : HarmonicRunsWith φ W d s m B κ hu finish) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H) :
    SensorRunsWith φ W d s m B κ hu finish := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hs := Gauge.strong_safe g hh hB (h₀.clipping hhalf) hc.gap.le hu hT h₃ hc.screens
  have hg := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed
  exact h.sensor g hg hs (Gauge.edge_ranges W φ m.half hB g.half h₁ hT hh
    (by change s.δ ≤ 4*(d.s.β/2); linarith only [hc.gap,s.beta]) (by linarith only [hu]) hg)

end Critical.Trajectory.Chart
