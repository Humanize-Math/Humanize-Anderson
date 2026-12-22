import Critical.ContinuedRuns
import Critical.ReadInputs

/-! The two schedules use one finite table. For each of them we
obtain exclusion and the strong initial bounds at the selected scale. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsContinuedChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

def ContinuedEstimates {β : ℝ} (p : Parameters α ρ β) : Prop :=
  10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
  ∃ᶠ b in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    ∃ᶠ k in atTop, ContinuedRuns φ W u p.readout (p.seed φ b)
      (p.candidate φ b l n) b (rateAt k) p.tiny

def ContinuedMotionFamily : Prop :=
  ∃ α b, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, ContinuedEstimates φ W u p

variable {φ W u d s m} [StandardBorelSpace Ω] [Nonempty Ω]

theorem calibrated_continued {H : ℝ} (hc : Calibrated φ W d s m B H) (hB : 0 < B)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hp : Alarm.Selection.Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hprice : Gauge.crudePrice m.half + 2 ≤ H)
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (h : ∃ᶠ k in atTop, ContinuedRuns φ W u d s m B (rateAt k) hu) :
    ∃ᶠ k in atTop, StillRuns φ W u d s m B (rateAt k) hu := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hcov := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2) := by
    obtain ⟨T,ht'⟩ := hhalf
    exact ⟨T,fun i hi hs => (ht' i hi hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price]) i.length_pos.le))⟩
  have hclip' : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2) := by
    obtain ⟨T,ht'⟩ := hhalf
    exact ⟨T,fun i hi hs => (ht' i hi hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hprice]) i.length_pos.le))⟩
  have hs := Gauge.strong_safe g hh hB hclip hc.gap.le hu hT h₃ hc.screens
  have ht := Gauge.cores g hh hB hc.gap.le hu hT hc.screens
  have hg := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed'
  have hw := gate_windows g hh hB hc.step hc.gap.le hu hT h₁ hseed'
  have hcov' := Gauge.half_covered g hh hB hc.gap.le hu hT hp hw
  refine (h.and_eventually (gains W φ m g hh hB hc.gap.le hu hT)).mono ?_
  rintro k ⟨hk,hv⟩
  exact hk.still hB g hα hclip hclip' h₃ hg ht hs hcov hcov' hw hv

theorem ContinuedEstimates.to_still {β : ℝ} {p : Parameters α ρ β}
    (h : ContinuedEstimates φ W u p) (hT : TalentiSharpSobolev4) :
    10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
    ∃ᶠ b in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
      ∃ᶠ k in atTop, StillRuns φ W u p.readout (p.seed φ b)
        (p.candidate φ b l n) b (rateAt k) p.tiny := by
  obtain ⟨H,hH,hprice,hh⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop (Gauge.crudePrice (p.base φ).half + 2)).and
      (calibrated φ W p hT))).exists
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  have he := seed_range (β := β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨h.1,(h.2.and_eventually (hc'.and (he.and ((eventually_gt_atTop (0:ℝ)).and
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      (Gauge.exists_large (β := p.readout.s.β) W φ)))))).mono ?_⟩
  rintro b ⟨⟨l,hr⟩,hhalf,hseed,hb,h₁,h₃⟩
  refine ⟨l,(hr.and_eventually ((hh b hb l).and (p.half_screen φ b W l hb hT))).mono ?_⟩
  rintro n ⟨hs,hc,hp⟩
  exact calibrated_continued hc hb p.tiny hT h₁ (h₃ _ _ hc.step) hseed hhalf hp
    (by rw [p.half_price]; exact hprice) h.1 hs

end Critical.Trajectory.Chart
