import Critical.MovingGridComplete
import Critical.AdaptiveRawComplete
import Critical.PathSlotEstimates

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance gridClosureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem fixed_grid_complete {α b β : ℝ} (p : Parameters α b β)
    (hT : TalentiSharpSobolev4) (κ : ℝ) : FixedGrid φ W p κ := by
  filter_upwards [half_raw_complete (φ:=φ) (W:=W) p hT κ] with B hB l
  filter_upwards [hB l] with n hn
  exact hn.mono fun _ hr => Or.inr hr

/-- All grid tests at one fixed choice of κ. The clipping level can still
depend on the parameter plan, as required by the construction. -/
theorem grid_bounds_complete (hT : TalentiSharpSobolev4) : GridBounds φ W := by
  refine ⟨1/1000000000,by norm_num,le_rfl,Filter.Eventually.frequently ?_⟩
  apply Filter.Eventually.of_forall
  intro β p
  exact ⟨fixed_grid_complete φ W p hT _,moving_grid_complete φ W p hT⟩

theorem motion_complete (hT : TalentiSharpSobolev4) : TestedMotionFamily φ W :=
  ((grid_bounds_complete φ W hT).family hT).tested hT

end Critical.Trajectory.Chart
