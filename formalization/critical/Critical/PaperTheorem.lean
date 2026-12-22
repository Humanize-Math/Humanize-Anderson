import Critical.GridClosure
import Critical.CountableNoise

/-! The only analytic input from outside the development is the
sharp Sobolev inequality in dimension four (Talenti). -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable (φ : UnitTorusMollifier)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- Theorem 1.1 on any probability space carrying the stated white noise. -/
theorem theorem_1_1_complete (hT : TalentiSharpSobolev4) (u : ℝ) :
    Theorem11 φ W u := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  exact (theorem_1_1_tested_motion hT (Trajectory.Chart.motion_complete φ V hT) u).change_noise W

/-- Uniqueness, finite centers, support, nondegeneracy and compatibility
of all positive Sobolev orders. -/
theorem critical_window_complete (hT : TalentiSharpSobolev4) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_complete φ W hT u).family

/-- Two arbitrary realizations have the very same limiting family. -/
theorem theorem_1_1_from_complete {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧ KernelFamily φ V u ν := by
  obtain ⟨ν,hν,hunique⟩ := critical_window_complete φ W hT u
  obtain ⟨ρ,hρ,_⟩ := critical_window_complete φ V hT u
  have he : ν = ρ := hν.independent hρ
  exact ⟨ν,⟨hν,he.symm ▸ hρ⟩,fun η hη => hunique η hη.1⟩

end Critical
