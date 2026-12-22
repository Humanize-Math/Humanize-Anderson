import Critical.PathSurveyMotion
import Critical.AnnularCalibration

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsAnnularChartMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def AnnularEstimates {α b β γ : ℝ} (p : Parameters α b β) (e : Parameters α b γ)
    (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, Seed.OffNodes γ γ B →
    ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop, ∃ l' : Alarm.Direct.List, ∃ n' : ℕ,
      AnnularRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n)
        (e.heatCandidate φ W B l' n') B κ p.tiny

def AnnularMotionFamily : Prop :=
  ∃ α b γ, ∃ e : Parameters α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
    ∃ κ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, AnnularEstimates φ W p e κ

variable {φ W}

theorem AnnularEstimates.sensor {α b β γ κ : ℝ} {p : Parameters α b β}
    {e : Parameters α b γ} (h : AnnularEstimates φ W p e κ)
    (hT : TalentiSharpSobolev4) :
    SurveyEstimates φ W p e κ := by
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hh : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  filter_upwards [h,hh,seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    Gauge.exists_large (β := p.readout.s.β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hB hhalf hseed h₁ h₃ hb hoff
  obtain ⟨l,hl⟩ := hB hoff
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT hprice hb l)).mono ?_⟩
  rintro n ⟨⟨l',n',hr⟩,hc,h₀,_⟩
  exact ⟨l',n',hr.calibrated hc hb hT h₁ hhalf (h₃ _ _ hc.step) hseed h₀⟩

theorem AnnularMotionFamily.sensor (h : AnnularMotionFamily φ W) (hT : TalentiSharpSobolev4) :
    SensorMotionFamily φ W := by
  obtain ⟨α,b,γ,e,hα,κ,hk,hh⟩ := h
  exact ⟨α,b,γ,e,hα,κ,hk,hh.mono fun _ ⟨p,hp⟩ => ⟨p,hp.sensor hT⟩⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_annular_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.AnnularMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_sensor_motion hT (h.sensor hT) u

theorem critical_window_annular_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.AnnularMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_annular_motion hT h u).family

theorem theorem_1_1_from_annular_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.AnnularMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_annular_motion hT h u).change_noise V

end Critical
