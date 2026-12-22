import Critical.SlotEstimates
import Critical.ScoreHeatReadable

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)



/-- All scales and alarms needed for the perturbation at the selected
direction. This is a consequence of calibration on the three grids. -/
def VisitPreparation (B : ℝ) : Prop :=
  (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
  Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2) ∧
  Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2) ∧
  ∀ᶠ V in atTop, ∀ᶠ J in atTop, Gauge.PaddedTriple W φ m B J V ∧
    (∀ᶠ N in atTop, Gauge.Core W φ m.half B J V N) ∧
    (∀ᶠ A in atTop, ∀ g : Gauge W φ m B A, g.SiteAlarms J V)

variable {φ W d s m}
open Alarm.Selection

theorem visit_preparation (hu : d.s.β ≤ 1/100000000) {H : ℝ}
    (hc : Calibrated φ W d s m B H) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : Alarm.OffBall.Clipping W φ H B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H)
    (h₁' : Gauge.HeatSource W φ m.half B H)
    (hp : Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13)) :
    VisitPreparation φ W d s m B := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hg := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed
  have hg₂ := gate_gauges m.half.half (show d.s.β/2/2 ≤ 10*s.half.half.δ by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed₂
  have hcores := Gauge.half_cores g hh hB hc.gap.le hu hT hp
  have htrip := Gauge.padded_triple W φ m hB g h₁ hT hh hc.gap.le hu h₃ hg hg₂
  have hread := h₀.readable hB g h₂ hT hh (by linarith only [hc.gap,s.beta]) hu h₃ hhalf
  refine ⟨h₃,h₀.clipping hhalf,h₁'.clipping hhalf,?_⟩
  unfold Gauge.Readable at hread
  filter_upwards [hcores,htrip,hread] with V hc ht hr
  filter_upwards [hc,ht,hr] with J hc ht hr
  obtain ⟨_,_,he⟩ := hr
  exact ⟨ht,hc,(he 2 le_rfl).mono fun _ hv => hv.site⟩

end Critical.Trajectory.Chart
