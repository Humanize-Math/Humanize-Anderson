import Critical.SurveyRuns
import Critical.TransitFlatBoardTests
import Critical.TransitSparseApply
import Critical.FlightCalibration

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

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)

def AnnularRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/400000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        OuterCellTests W φ m B J R N C θ M hu) ∧
      Batch.SensorControl W φ m e B J R (observe W φ m B J R a) κ

variable {φ W d s m e}

theorem AnnularRuns.sensor {hu : d.s.β ≤ 1/100000000}
    (h : AnnularRuns φ W d s m e B κ hu) (g : Alarm.Family m)
    (hgauge : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (he : ∀ R, ∀ᶠ J in atTop, ∀ᶠ A in atTop, Gauge.EdgeRange W φ m.half B J R A) :
    SensorRuns φ W d s m e B κ hu := by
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

end Critical.Trajectory.Chart
