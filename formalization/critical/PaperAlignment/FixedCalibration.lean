import PaperAlignment.FixedDecayRun
import PaperAlignment.FixedJoint
import PaperAlignment.DecayCalibrated


noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance fixedCalibratedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {φ W u d s m}

theorem calibrated_reference {G : ℝ → ℝ → DirectionTest} {H : ℝ} (hc : Calibrated φ W d s m B H) (hB : 0 < B)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : Alarm.OffBall.Clipping W φ H B)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (hp₂ : Alarm.Selection.Screens W φ m.half.half 2 B (Gauge.crudePrice m.half.half + 13))
    (h₀ : Gauge.HeatSource W φ m B H)
    (h₀' : Gauge.HeatSource W φ m.half B H)
    (h₀₂ : Gauge.HeatSource W φ m.half.half B H)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hreset : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C : ℝ} (a₀ : Rules),
      LensWindow W φ m B J R α (observe W φ m B J R
        (observe W φ m.half B J R (observeEnd W φ m B J R C α a₀))))
    (hp : Alarm.Selection.Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (h : ReferenceRuns φ W d s m G B hu) :
    ReferenceJoint φ W m B α := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hcov := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have hclip := h₀.clipping hhalf
  have hs := Gauge.strong_safe g hh hB hclip hc.gap.le hu hT h₃ hc.screens
  have ht := Gauge.cores g hh hB hc.gap.le hu hT hc.screens
  have hsc := Spatial.all_scarce W φ m 2 (by norm_num) g hh hB h₁ hc.gap.le hu hT
  have hg₂ := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed'
  have hw := gate_windows g hh hB hc.step hc.gap.le hu hT h₁ hseed'
  have hcov' := Gauge.half_covered g hh hB hc.gap.le hu hT hp hw
  have hg₃ := gate_gauges m.half.half (show d.s.β/2/2 ≤ 10*s.half.half.δ by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed₂
  have hw₂ := gate_windows_twice g.half hh hB
    (by change d.s.β/2 ≤ 10*s.δ; linarith only [hc.step,s.beta])
    (by change s.δ ≤ 2*(d.s.β/2); linarith only [hc.gap]) (by linarith only [hu]) hT h₁ hseed₂
  have hcov₂ := Gauge.quarter_covered g hh hB hc.gap.le hu hT hp₂ hw₂
  have hr₀ := h₀.readable hB g h₂ hT hh (by linarith only [hc.gap,s.beta]) hu h₃ hhalf
  have hr₁ := h₀'.readable hB g.half h₂ hT hh
    (by change s.δ ≤ 4*(d.s.β/2); linarith only [hc.gap,s.beta]) (by linarith only [hu]) hg₂ hhalf
  have hr₂ := h₀₂.readable hB g.half.half h₂ hT hh
    (by change s.δ ≤ 4*(d.s.β/2/2); linarith only [hc.gap,s.beta]) (by linarith only [hu]) hg₃ hhalf
  obtain ⟨k,hsc',hp,hg⟩ := (hsc.and
    ((uniform_closed W φ m 2 (by norm_num) g hB hT).and
    (gains W φ m g hh hB hc.gap.le hu hT))).exists
  have hp' : ∀ J : ℝ, ∃ e : Method.TailRange,
      Method.PeelControl W φ s m 2 B J (rateAt k) e :=
    fun J => by obtain ⟨e,he,_⟩ := hp J; exact ⟨e,he⟩
  have hstep := h.decays (r := rateAt k) hB g hα hclip hr₀ hr₁ hr₂ hcov₂ hw₂ h₃ ht hs hcov hcov' hw hg
  exact hstep.references hu hB g hp' hsc' h₃ hclip ht hg hreset

end Critical.Trajectory.Chart
