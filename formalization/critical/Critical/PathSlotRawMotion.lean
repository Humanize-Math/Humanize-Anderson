import Critical.SlotRawEstimates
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

theorem SlotRawMotionFamily.flight (h : SlotRawMotionFamily φ W) (hjets : DecisionRule φ W) (hT : TalentiSharpSobolev4) :
    FlightMotionFamily φ W := by
  obtain ⟨α,b,hα,κ,hk,hh⟩ := h.sections hjets hT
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

theorem theorem_1_1_slot_raw_motion (hT : TalentiSharpSobolev4)
    (hjets : Trajectory.Chart.DecisionRule φ W) (h : Trajectory.Chart.SlotRawMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_flight_motion hT (h.flight hjets hT) u

theorem critical_window_slot_raw_motion (hT : TalentiSharpSobolev4)
    (hjets : Trajectory.Chart.DecisionRule φ W) (h : Trajectory.Chart.SlotRawMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_slot_raw_motion hT hjets h u).family

theorem theorem_1_1_from_slot_raw_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (hjets : Trajectory.Chart.DecisionRule φ W) (h : Trajectory.Chart.SlotRawMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_slot_raw_motion hT hjets h u).change_noise V

end Critical
