import Critical.PathPairMotion

/-! Local estimates chosen simultaneously for all values of the
critical-window parameter. No trajectory or mass box is quantified
in these estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  [StandardBorelSpace Ω] [Nonempty Ω]

open Method.MeanPath Method.Vary Alarm.Selection

def UniformEstimates {α ρ β : ℝ} (p : Parameters α ρ β) : Prop :=
  10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
  ∃ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    UniformRuns φ W p.readout (p.seed φ B) (p.candidate φ B l n) B p.tiny

def UniformMotionFamily : Prop :=
  ∃ α b, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, UniformEstimates φ W p

variable {φ W}

theorem UniformMotionFamily.pair (h : UniformMotionFamily φ W) (u : ℝ) :
    PairMotionFamily φ W u := by
  obtain ⟨α,b,h⟩ := h
  refine ⟨α,b,h.mono ?_⟩
  rintro β ⟨p,hα,hp⟩
  refine ⟨p,hα,hp.mono ?_⟩
  rintro B ⟨l,hl⟩
  refine ⟨l,hl.mono ?_⟩
  intro n hn
  exact (Eventually.of_forall fun k => hn.pair u (rateAt k)).frequently

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_uniform_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.UniformMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_pair_motion hT (h.pair u)

theorem critical_window_uniform_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.UniformMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_uniform_motion hT h u).family

theorem theorem_1_1_from_uniform_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.UniformMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_uniform_motion hT h u).change_noise V

end Critical
