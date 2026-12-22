import PaperAlignment.VaryOriginRuns
import Critical.TestedCalibration

/-! Obtain the paired records directly from the heat-calibrated tests. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance varyOriginCalibrateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {φ W u d s m}
variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}

theorem calibrated_duo
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hstart : ∀ᶠ n in atTop, Seed.Start φ (Seed.copy W 0) s.setup (2+1) B (x n).i.length (x n).i)
    (hbox : ∀ᶠ j in atTop, ∀ᶠ R in atTop, ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧ 1 ≤ b.M ∧
          (∀ i, b.time i = Seed.micro (2+1) B i) ∧
          ∀ᶠ J in atTop,
            let A := (rateAt j).height φ d.s.β J
            6*b.B ≤ A ∧ b.M < J ∧ (∃ f, MeasuredFamily W φ m u B J A b f) ∧
              ∀ᶠ k in atTop, 30/d.s.β ≤ scale k ∧ Method.Vary.Control W φ m 2 B J b.B A k)
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    {c' : ℕ → ℝ} {ν' : Law}
    (hν' : Tendsto (fun n => (x n).law φ W (c' n)) atTop (𝓝 ν')) (hpos' : 0 < Critical.score ν')
    (hra : 0 < α) (hα' : 20*α ≤ 1) (hfixed : FixedRange φ W d 2 B)
    (hexit : ExitRange φ W (d.s.β/2/2) B)
    {G : ℝ → ℝ → DirectionTest} {H : ℝ} (hc : Calibrated φ W d s m B H) (hB : 0 < B)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : Alarm.OffBall.Clipping W φ H B)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hseed' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hsup : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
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
    (h : TwinRuns φ W d s m G B hu) :
    DuoRoutes φ W u d s m B x c c' := by
  have hw₀ := hw
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hcov := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have h₄ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := h₂
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hclip := h₀.clipping hhalf
  have hclip' := h₀'.clipping hhalf
  have hs := Gauge.strong_safe g hh hB hclip hc.gap.le hu hT h₃ hc.screens
  have ht := Gauge.cores g hh hB hc.gap.le hu hT hc.screens
  have hsc := Spatial.all_scarce W φ m 2 (by norm_num) g hh hB h₁ hc.gap.le hu hT
  have hg₂ := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed'
  have hw := gate_windows g hh hB hc.step hc.gap.le hu hT h₁ hseed'
  have hcore₁ := Gauge.half_cores g hh hB hc.gap.le hu hT hp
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
  obtain ⟨k,hbox',hsc',hp,hhalf,hquart,hg⟩ :=
    (hbox.and (hsc.and ((uniform_closed W φ m 2 (by norm_num) g hB hT).and
    ((uniform_closed W φ m.half 2 (by norm_num) g.half hB hT).and
    ((uniform_closed W φ m.half.half 2 (by norm_num) g.half.half hB hT).and
    (gains W φ m g hh hB hc.gap.le hu hT)))))).exists
  have hhalf' : ∀ J : ℝ, ∃ e : Method.TailRange,
      Method.PeelControl W φ s.half m.half 2 B J (rateAt k) e :=
    fun J => by obtain ⟨e,he,_⟩ := hhalf J; exact ⟨e,he⟩
  have hp' : ∀ J : ℝ, ∃ e : Method.TailRange,
      Method.PeelControl W φ s m 2 B J (rateAt k) e :=
    fun J => by obtain ⟨e,he,_⟩ := hp J; exact ⟨e,he⟩
  have hstep := h.rays (r := rateAt k) hB g hα hclip hr₀ hr₁ hr₂ hcov₂ hw₂ h₃ ht hs hcov hcov' hw hg
  have hgrid := hstep.prepare (u:=u) hu hB g hp' hsc' h₃ hclip ht hs hg
  exact hgrid.duo_routes hw₀ hstart hbox' hν hpos hν' hpos' hra hα' hc.basis hfixed hexit hquart hsc'
    hu hB g hp hhalf' hseed hseed' hc.step hc.gap.le hh hT hc.basis.normalized h₁ h₄
    h₃ hg hreset hclip' hcore₁ hw₂ hsup

end Critical.Trajectory.Chart
