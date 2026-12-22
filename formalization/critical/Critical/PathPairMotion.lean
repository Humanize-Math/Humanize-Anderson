import Critical.PairCalibration
import Critical.TransitEndWindows
import Critical.ReadInputs

/-! The trajectory theorem with the diagonal estimates and initial covariance supplied internally. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsPairChartMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable {φ W u d s m} [StandardBorelSpace Ω] [Nonempty Ω]

theorem PairEstimates.inputs {β : ℝ} {p : Parameters α ρ β} (h : PairEstimates φ W u p)
    (hT : TalentiSharpSobolev4) : ReadMotionInputs φ W u p.readout := by
  obtain ⟨H,hH,hprice,hprice₂,hh⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop (Gauge.crudePrice (p.base φ).half + 2)).and
      ((eventually_ge_atTop (Gauge.crudePrice (p.base φ).half.half + 2)).and
        (calibrated_wide φ W p hT)))).exists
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
  obtain ⟨n,hs,⟨hc,_⟩,hp,hp₂⟩ := (hr.and_eventually ((hh b hb hseed' l).and
    ((p.half_screen φ b W l hb hT).and (p.quarter_screen φ b W l hb hT)))).exists
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.candidate φ b l n).H := by rw [hc.score]; norm_num
  have hr' := hw _ hc.basis hseed g hh hb hc.step hc.gap.le p.tiny hT h₁
  exact ⟨p.seed φ b,p.candidate φ b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,hc.price,calibrated_pair_runs hc hb p.tiny hT h₁ h₂ (h₃ _ _ hc.step) hseed hseed'
    (hsup _ hseed' hc.basis.half) hseed₂ hp₂ (by rw [p.quarter_price]; exact hprice₂) hhalf (hr'.mono fun _ hR => hR.mono fun _ hJ {C} => hJ (C := C) h.1)
    hp (by rw [p.half_price]; exact hprice) h.1 hs⟩

theorem PairMotionFamily.selected (h : PairMotionFamily φ W u)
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
local instance pairPathChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_pair_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.PairMotionFamily φ W u) : Theorem11 φ W u :=
  ((h.selected hT).observations hT).result

theorem critical_window_pair_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.PairMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_pair_motion hT h).family

theorem theorem_1_1_from_pair_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.PairMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_pair_motion hT h).change_noise V

end Critical
