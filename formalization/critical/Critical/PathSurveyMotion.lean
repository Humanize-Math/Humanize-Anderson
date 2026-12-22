import Critical.PathFlightMotion
import Critical.SurveyRuns

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsSurveyChartMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SurveyEstimates {α b β γ : ℝ} (p : Parameters α b β) (e : Parameters α b γ)
    (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, Seed.OffNodes γ γ B →
    ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop, ∃ l' : Alarm.Direct.List, ∃ n' : ℕ,
      SensorRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n)
        (e.heatCandidate φ W B l' n') B κ p.tiny

def SensorMotionFamily : Prop :=
  ∃ α b γ, ∃ e : Parameters α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
    ∃ κ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, SurveyEstimates φ W p e κ

variable {φ W}

theorem SensorMotionFamily.flight (h : SensorMotionFamily φ W) (hT : TalentiSharpSobolev4) :
    FlightMotionFamily φ W := by
  obtain ⟨α,b,γ,e,hα,κ,hk,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ γ ∧ 8000000*(β/2) < 3*κ := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds e.positive),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (gt_mem_nhds (show (0:ℝ) < κ/8000000 by positivity))] with β hβ hκ
    exact ⟨hβ,by linarith only [hk,hκ]⟩
  refine ⟨α,b,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hβ,hκ⟩
  refine ⟨p,hα,((Seed.off_nodes γ γ).and_eventually (hp.and (Gauge.fast_source φ W e hT))).mono ?_⟩
  rintro B ⟨hB,hp,hf⟩
  obtain ⟨l,hl⟩ := hp hB
  refine ⟨l,hl.mono ?_⟩
  rintro n ⟨l',n',hr⟩
  exact hr.flight (hf l' n') hβ hB hk hκ

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_sensor_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SensorMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_flight_motion hT (h.flight hT) u

theorem critical_window_sensor_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SensorMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_sensor_motion hT h u).family

theorem theorem_1_1_from_sensor_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.SensorMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_sensor_motion hT h u).change_noise V

end Critical
