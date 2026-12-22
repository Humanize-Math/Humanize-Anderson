import Critical.AdaptiveSensorWindows
import Critical.PulseFlight

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance pathRatedSensorsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {φ W}
theorem RatedSensorFamily.sections (h : RatedSensorFamily φ W) (hT : TalentiSharpSobolev4) :
    ∃ α b, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
      ∃ κ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ), 8000000*(β/2) < 3*κ ∧
        ∃ p : Parameters α b β, PulseSectionMotionEstimates φ W p κ := by
  obtain ⟨α,b,γ,hα,hu,κ,hk,hk',hh⟩ := h
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ κ/4000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by positivity))
  have hs' : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/200000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  refine ⟨α,b,hα,κ,hk,(hh.and_eventually (hs.and hs')).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hb,hβ⟩
  exact ⟨by linarith only [hb,hk],p,hp.sections (half_windows p hT) hT (by linarith only [hβ])
    (by linarith only [hb,hk]) hk hk' hu⟩

theorem RatedSensorFamily.flight (h : RatedSensorFamily φ W) (hT : TalentiSharpSobolev4) :
    FlightMotionFamily φ W := by
  obtain ⟨α,b,hα,κ,hk,hh⟩ := h.sections hT
  refine ⟨α,b,hh.mono ?_⟩
  rintro β ⟨hκ,p,hp⟩
  exact ⟨p,hp.flight hT hα hk hκ⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_rated_sensors (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.RatedSensorFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_flight_motion hT (h.flight hT) u

theorem critical_window_rated_sensors (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.RatedSensorFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_rated_sensors hT h u).family

theorem theorem_1_1_from_rated_sensors {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.RatedSensorFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_rated_sensors hT h u).change_noise V

end Critical
