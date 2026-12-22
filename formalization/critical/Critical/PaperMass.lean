import Critical.PathMassRecovery
import Critical.PaperTheorem

/-! The two divergent terms are subtracted before taking the limit.
The observable sequence is independent of both mass parameters. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable (φ : UnitTorusMollifier)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem mass_difference_complete (hT : TalentiSharpSobolev4) (u : ℝ) :
    ∃ (c : ℝ) (J : ℕ → Fourier → ℝ), 0 < c ∧
      (∀ j, Continuous (J j)) ∧
      (∀ j z, |J j z| ≤ Real.exp (c * scale j / 2)) ∧
      (∀ j z w, |J j z - J j w| ≤ Real.exp (c * scale j / 2) * dist z w) ∧
      ∀ {ν : ℝ → Law}, KernelFamily φ W u ν →
      ∀ m₁ m₂, Tendsto (fun j =>
        (∫ z, J j z ∂(ν m₂ : Measure Fourier)) -
        (∫ z, J j z ∂(ν m₁ : Measure Fourier))) atTop (𝓝 (m₂-m₁)) := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  have hm := Trajectory.Chart.motion_complete φ V hT
  let d := hm.massEstimates hT u
  refine ⟨d.rate,d.observable.J,d.positive,d.observable.continuous,
    d.observable.bound,d.observable.lip,?_⟩
  intro ν hν
  obtain ⟨ρ,hρ,_⟩ := critical_window_tested_motion hT hm u
  have he : ν = ρ := hν.independent hρ
  subst ρ
  exact mass_difference_tested_motion hT hm u hρ

end Critical
