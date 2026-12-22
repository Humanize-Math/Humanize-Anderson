import Critical.PathTestedMotion

/-! Section 14. A single chart and a single sequence of observables measure
mass differences for all members of the limiting kernel family. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance massRecoveryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

namespace Trajectory.Chart
open FirstContact

theorem TestedMotionFamily.mass_estimates (h : TestedMotionFamily φ W)
    (hT : TalentiSharpSobolev4) (u : ℝ) :
    ∃ q : Chart, Nonempty (LocalEstimates φ (Seed.copy W 0) lawHomeo
      (scheme (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u) u MatrixProbe.law) := by
  obtain ⟨ρ,_,hf⟩ := (h.selected (u:=u) hT).observations hT
  obtain ⟨β,q,hq,_⟩ := hf.exists
  exact ⟨q,hq.estimates⟩

/-- The selected estimates depend only on the tested motion and the window. -/
def TestedMotionFamily.massEstimates (h : TestedMotionFamily φ W)
    (hT : TalentiSharpSobolev4) (u : ℝ) :=
  (h.mass_estimates hT u).choose_spec.some

end Trajectory.Chart

theorem mass_difference_tested_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.TestedMotionFamily φ W) (u : ℝ) :
    ∀ {ν : ℝ → Law}, KernelFamily φ W u ν →
      ∀ m₁ m₂, Tendsto (fun j => (h.massEstimates hT u).observable.value j (ν m₂) -
        (h.massEstimates hT u).observable.value j (ν m₁)) atTop (𝓝 (m₂-m₁)) := by
  letI := levyProkhorov_complete Fourier
  intro ν hν
  exact mass_difference (h.massEstimates hT u) (hν.windowLimit.change_noise (Seed.copy W 0))

theorem critical_window_mass_tested_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.TestedMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧
      ∀ m₁ m₂, Tendsto (fun j => (h.massEstimates hT u).observable.value j (ν m₂) -
        (h.massEstimates hT u).observable.value j (ν m₁)) atTop (𝓝 (m₂-m₁)) := by
  obtain ⟨ν,hν,hu⟩ := critical_window_tested_motion hT h u
  exact ⟨ν,⟨hν,mass_difference_tested_motion hT h u hν⟩,fun ρ hρ => hu ρ hρ.1⟩

end Critical
