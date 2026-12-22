import Critical.PausedRawEstimates
import Critical.PathSlotRawMotion
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem PausedRawMotionFamily.flight (h : PausedRawMotionFamily φ W) (hjets : SignalRule φ W)
    (hT : TalentiSharpSobolev4) : FlightMotionFamily φ W :=
  (h.slot hjets hT).flight hjets.decision hT

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_paused_raw_motion (hT : TalentiSharpSobolev4)
    (hjets : Trajectory.Chart.SignalRule φ W) (h : Trajectory.Chart.PausedRawMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_flight_motion hT (h.flight hjets hT) u

theorem critical_window_paused_raw_motion (hT : TalentiSharpSobolev4)
    (hjets : Trajectory.Chart.SignalRule φ W) (h : Trajectory.Chart.PausedRawMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_paused_raw_motion hT hjets h u).family

theorem theorem_1_1_from_paused_raw_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (hjets : Trajectory.Chart.SignalRule φ W) (h : Trajectory.Chart.PausedRawMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_paused_raw_motion hT hjets h u).change_noise V

end Critical
