import Critical.TestedCalibration
import Critical.TransitEndWindows
import Critical.ReadInputs

/-! The trajectory theorem with the diagonal estimates and initial covariance supplied internally. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsTestedChartMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def TestedEstimates {α ρ β : ℝ} (p : Parameters α ρ β) : Prop :=
  10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
  ∃ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    ∃ G, TestedRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n) G B p.tiny

def TestedMotionFamily : Prop :=
  ∃ α b, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, TestedEstimates φ W p


variable {φ W u d s m}

theorem TestedEstimates.inputs {β : ℝ} {p : Parameters α ρ β} (h : TestedEstimates φ W p)
    (hT : TalentiSharpSobolev4) : ReadMotionInputs φ W u p.readout := by
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hL : (0:ℝ) ≤ 2 := by norm_num
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  have seeds := (seed_range (β := β) φ (Seed.copy W 0) hL).and
    ((seed_range (β := β/2) φ (Seed.copy W 0) hL).and
      (seed_range (β := β/2/2) φ (Seed.copy W 0) hL))
  have hw := end_windows W φ β
  refine ⟨H,hH,((h.2.and_eventually (hw.and (Gauge.supplied W φ))).and_eventually (hc'.and (seeds.and ((eventually_gt_atTop (0:ℝ)).and
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      ((Alarm.OffBall.clipping W φ hH).and (Gauge.exists_large (β := p.readout.s.β) W φ))))))).mono ?_⟩
  rintro b ⟨⟨⟨l,hr⟩,hw,hsup⟩,hhalf,⟨hseed,hseed',hseed₂⟩,hb,h₁,h₂,h₃⟩
  obtain ⟨n,⟨G,hs⟩,hc,h₀,h₀',h₀₂,hp,hp₂⟩ :=
    (hr.and_eventually (calibrated_heat φ W p hT hprice hb l)).exists
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.heatCandidate φ W b l n).H := by rw [hc.score]; norm_num
  have hr' := hw _ hc.basis hseed g hh hb hc.step hc.gap.le p.tiny hT h₁
  exact ⟨p.heatSeed φ W b,p.heatCandidate φ W b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,hc.price,calibrated_tested_runs hc hb p.tiny hT h₁ h₂ (h₃ _ _ hc.step) hseed hseed'
    (hsup _ hseed' hc.basis.half) hseed₂ hp₂ h₀ h₀' h₀₂ hhalf (hr'.mono fun _ hR => hR.mono fun _ hJ {C} => hJ (C := C) h.1)
    hp h.1 hs⟩

theorem TestedMotionFamily.selected (h : TestedMotionFamily φ W)
    (hT : TalentiSharpSobolev4) : ReadMotionFamily φ W u := by
  obtain ⟨a,b,hr⟩ := h
  obtain ⟨_,p,_⟩ := hr.exists
  refine ⟨a,p.rate,hr.mono ?_⟩
  rintro β ⟨hp,he⟩
  exact ⟨a,hp.readout,rfl,le_refl 63,le_rfl,hp.upper,he.inputs hT⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_tested_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.TestedMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  (((h.selected (u:=u) hT).observations hT).result)

theorem critical_window_tested_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.TestedMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_tested_motion hT h u).family

theorem theorem_1_1_from_tested_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.TestedMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_tested_motion hT h u).change_noise V

end Critical
