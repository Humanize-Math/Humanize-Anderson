import Critical.RowBalanceEstimates
import Critical.PulseFlight

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem RowBalanceMotionFamily.flight (h : RowBalanceMotionFamily φ W) (hT : TalentiSharpSobolev4) :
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

theorem theorem_1_1_row_balance_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.RowBalanceMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_flight_motion hT (h.flight hT) u

theorem critical_window_row_balance_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.RowBalanceMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_row_balance_motion hT h u).family

theorem theorem_1_1_from_row_balance_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.RowBalanceMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_row_balance_motion hT h u).change_noise V

end Critical
