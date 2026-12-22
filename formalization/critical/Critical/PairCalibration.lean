import Critical.PairChecks
import Critical.TransitWideCoverage
import Critical.ContinuedCalibration
import Critical.ReadInputs

/-! The trajectory theorem with the diagonal estimates and initial covariance supplied internally. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsPairChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PairEstimates {β : ℝ} (p : Parameters α ρ β) : Prop :=
  10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
  ∃ᶠ b in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    ∃ᶠ k in atTop, PairRuns φ W u p.readout (p.seed φ b)
      (p.candidate φ b l n) b (rateAt k) p.tiny

def PairMotionFamily : Prop :=
  ∃ α b, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, PairEstimates φ W u p

variable {φ W u d s m}

theorem calibrated_pair_runs {H : ℝ} (hc : Calibrated φ W d s m B H) (hB : 0 < B)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : Alarm.OffBall.Clipping W φ H B)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hseed' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hsup : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (hp₂ : Alarm.Selection.Screens W φ m.half.half 2 B (Gauge.crudePrice m.half.half + 13))
    (hprice₂ : Gauge.crudePrice m.half.half + 2 ≤ H)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hreset : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C : ℝ} (a₀ : Rules),
      LensWindow W φ m B J R α (observe W φ m B J R
        (observe W φ m.half B J R (observeEnd W φ m B J R C α a₀))))
    (hp : Alarm.Selection.Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hprice : Gauge.crudePrice m.half + 2 ≤ H)
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (h : ∃ᶠ k in atTop, PairRuns φ W u d s m B (rateAt k) hu) :
    ∃ᶠ k in atTop, SelectedReads φ W u d s m B (rateAt k) := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hcov := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have h₄ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := h₂
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2) := by
    obtain ⟨T,ht'⟩ := hhalf
    exact ⟨T,fun i hi hs => (ht' i hi hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price]) i.length_pos.le))⟩
  have hclip' : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2) := by
    obtain ⟨T,ht'⟩ := hhalf
    exact ⟨T,fun i hi hs => (ht' i hi hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hprice]) i.length_pos.le))⟩
  have hclip₂ : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half.half+2) (B/2) := by
    obtain ⟨T,ht'⟩ := hhalf
    exact ⟨T,fun i hi hs => (ht' i hi hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hprice₂]) i.length_pos.le))⟩
  have hs := Gauge.strong_safe g hh hB hclip hc.gap.le hu hT h₃ hc.screens
  have ht := Gauge.cores g hh hB hc.gap.le hu hT hc.screens
  have hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.JetSafe W φ m B J R N :=
    hs.mono fun _ hr => hr.mono fun _ hj => hj.mono fun _ hn => hn.jet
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
  refine (h.and_eventually (hsc.and ((uniform_closed W φ m 2 (by norm_num) g hB hT).and
    ((uniform_closed W φ m.half 2 (by norm_num) g.half hB hT).and
    (gains W φ m g hh hB hc.gap.le hu hT))))).mono ?_
  rintro k ⟨hk,hsc',hp,hhalf,hg⟩
  have hhalf' : ∀ J : ℝ, ∃ e : Method.TailRange,
      Method.PeelControl W φ s.half m.half 2 B J (rateAt k) e :=
    fun J => by obtain ⟨e,he,_⟩ := hhalf J; exact ⟨e,he⟩
  have hp' : ∀ J : ℝ, ∃ e : Method.TailRange,
      Method.PeelControl W φ s m 2 B J (rateAt k) e :=
    fun J => by obtain ⟨e,he,_⟩ := hp J; exact ⟨e,he⟩
  have hstep := hk.slope hB g hα hclip hclip' hclip₂ hg₃ hcov₂ hw₂ h₃ hg₂ ht hs hcov hcov' hw hg
  have hgrid := hstep.prepare hB g hp' hsc' h₃ hclip ht hs hg
  exact (hgrid.timed hB g hp hhalf' hseed hseed' hc.step hc.gap.le hh hT
    hc.basis.normalized h₁ h₄ hfield h₃ hg hreset hclip' hcore₁ hsup hw₂).selected hB g hp hhalf' hseed hseed' hc.step hc.gap.le hh hT
    hc.basis.normalized h₄ hclip hcov hsc' h₃ hg


end Critical.Trajectory.Chart
