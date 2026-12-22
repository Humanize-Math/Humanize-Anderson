import Critical.SlopeRuns
import Critical.ReadInputs

/-! The trajectory theorem with the diagonal estimates and initial covariance supplied internally. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsSlopeChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

def SlopeEstimates {β : ℝ} (p : Parameters α ρ β) : Prop :=
  10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
  ∃ᶠ b in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    ∃ᶠ k in atTop, SlopeRuns φ W u p.readout (p.seed φ b)
      (p.candidate φ b l n) b (rateAt k) p.tiny

def SlopeMotionFamily : Prop :=
  ∃ α b, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, SlopeEstimates φ W u p

variable {φ W u d s m} [StandardBorelSpace Ω] [Nonempty Ω]

theorem calibrated_slope {H : ℝ} (hc : Calibrated φ W d s m B H) (hB : 0 < B)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : Alarm.OffBall.Clipping W φ H B)
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hseed' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hreset : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C : ℝ} (a₀ : Rules),
      LensWindow W φ m B J R α (observe W φ m B J R
        (observe W φ m.half B J R (observeTests W φ m B J R C α a₀))))
    (h : ∃ᶠ k in atTop, SlopeRuns φ W u d s m B (rateAt k) hu) :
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
  have hs := Gauge.strong_safe g hh hB hclip hc.gap.le hu hT h₃ hc.screens
  have ht := Gauge.cores g hh hB hc.gap.le hu hT hc.screens
  have hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.JetSafe W φ m B J R N :=
    hs.mono fun _ hr => hr.mono fun _ hj => hj.mono fun _ hn => hn.jet
  have hsc := Spatial.all_scarce W φ m 2 (by norm_num) g hh hB h₁ hc.gap.le hu hT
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
  have hgrid := hk.grid hB g hp' hsc' h₃ hclip ht hs hg
  exact ((hgrid.moving hB g hp' hsc' h₃ hfield hg).timed hB g hp hhalf' hseed hseed' hc.step hc.gap.le hh hT
    hc.basis.normalized h₁ h₄ hfield h₃ hg hreset).selected hB g hp hhalf' hseed hseed' hc.step hc.gap.le hh hT
    hc.basis.normalized h₄ hclip hcov hsc' h₃ hg

theorem SlopeEstimates.inputs {β : ℝ} {p : Parameters α ρ β} (h : SlopeEstimates φ W u p)
    (hT : TalentiSharpSobolev4) : ReadMotionInputs φ W u p.readout := by
  obtain ⟨H,hH,hh⟩ := ((eventually_ge_atTop (0:ℝ)).and (calibrated_wide φ W p hT)).exists
  have hL : (0:ℝ) ≤ 2 := by norm_num
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  have seeds := (seed_range (β := β) φ (Seed.copy W 0) hL).and
    (seed_range (β := β/2) φ (Seed.copy W 0) hL)
  have hw := lens_windows W φ β
  refine ⟨H,hH,((h.2.and_eventually hw).and_eventually (hc'.and (seeds.and ((eventually_gt_atTop (0:ℝ)).and
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      ((Alarm.OffBall.clipping W φ hH).and (Gauge.exists_large (β := p.readout.s.β) W φ))))))).mono ?_⟩
  rintro b ⟨⟨⟨l,hr⟩,hw⟩,hhalf,⟨hseed,hseed'⟩,hb,h₁,h₂,h₃⟩
  obtain ⟨n,hs,hc,_⟩ := (hr.and_eventually (hh b hb hseed' l)).exists
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.candidate φ b l n).H := by rw [hc.score]; norm_num
  have hr' := hw _ hc.basis hseed g hh hb hc.step hc.gap.le p.tiny hT h₁
  exact ⟨p.seed φ b,p.candidate φ b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,hc.price,calibrated_slope hc hb p.tiny hT h₁ h₂ (h₃ _ _ hc.step) hseed hseed' hhalf (hr'.mono fun _ hR => hR.mono fun _ hJ {C} => hJ (C := C) h.1) hs⟩

theorem SlopeMotionFamily.selected (h : SlopeMotionFamily φ W u)
    (hT : TalentiSharpSobolev4) : ReadMotionFamily φ W u := by
  obtain ⟨a,b,hr⟩ := h
  obtain ⟨_,p,_⟩ := hr.exists
  refine ⟨a,p.rate,hr.mono ?_⟩
  rintro β ⟨hp,he⟩
  exact ⟨a,hp.readout,rfl,le_refl 63,le_rfl,hp.upper,he.inputs hT⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance slopePathChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_slope_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SlopeMotionFamily φ W u) : Theorem11 φ W u :=
  ((h.selected hT).observations hT).result

theorem critical_window_slope_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SlopeMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_slope_motion hT h).family

theorem theorem_1_1_from_slope_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.SlopeMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_slope_motion hT h).change_noise V

end Critical
