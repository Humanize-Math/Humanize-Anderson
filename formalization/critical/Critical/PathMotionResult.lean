import Critical.PathMotionLimit

/-! Conditional theorem with the base mass selected by the actual
sequence of stopped means. -/

noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.MotionFamily φ W u) : Theorem11 φ W u :=
  (h.observations hT).result

theorem critical_window_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.MotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_motion hT h).family

theorem theorem_1_1_from_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.MotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_motion hT h).change_noise V

end Critical
