import Critical.AdaptiveSensorWindows
import Critical.SlotEstimates

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance pathSlotVisitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem SlotFamily.tested (h : SlotFamily φ W) (hT : TalentiSharpSobolev4) :
    TestedMotionFamily φ W := by
  obtain ⟨α,b,γ,hα,hu,κ,hk,hk',hh⟩ := h
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ κ/4000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by positivity))
  have hs' : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/200000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  refine ⟨α,b,(hh.and_eventually (hs.and hs')).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hb,hβ⟩
  exact ⟨p,hp.tested (half_windows p hT) hT (by linarith only [hβ])
    (by linarith only [hb,hk]) hk hk' hu hα (by linarith only [hb,hk])⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_slot_estimates (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SlotFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_tested_motion hT (h.tested hT) u

theorem critical_window_slot_estimates (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SlotFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_slot_estimates hT h u).family

theorem theorem_1_1_from_slot_estimates {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.SlotFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_slot_estimates hT h u).change_noise V

end Critical
