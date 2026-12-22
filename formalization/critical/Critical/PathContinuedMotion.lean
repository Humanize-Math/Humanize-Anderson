import Critical.ContinuedCalibration
import Critical.PathStillMotion

/-! The terminal comparisons share the same solution of the shooting system. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance continuedPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ContinuedMotionFamily.still (h : ContinuedMotionFamily φ W u)
    (hT : TalentiSharpSobolev4) : StillMotionFamily φ W u := by
  obtain ⟨a,b,hr⟩ := h
  refine ⟨a,b,hr.mono ?_⟩
  rintro β ⟨p,hp⟩
  exact ⟨p,hp.to_still hT⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance continuedPathChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_continued_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ContinuedMotionFamily φ W u) : Theorem11 φ W u :=
  (((h.still hT).selected hT).observations hT).result

theorem critical_window_continued_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ContinuedMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_continued_motion hT h).family

theorem theorem_1_1_from_continued_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.ContinuedMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_continued_motion hT h).change_noise V

end Critical
