import PaperAlignment.BoundedWindow
import FixedMass.Talenti
import Critical.PaperDeterministic
import Critical.PaperMass

/-! The model is the only input. The sharp inequality is proved by FixedMass. -/
noncomputable section
namespace Critical.Paper
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable (φ : UnitTorusMollifier)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem theorem_1_1 (u : ℝ) : Theorem11 φ W u :=
  BL.exact_window φ W u

theorem critical_window (u : ℝ) : ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1 φ W u).family

theorem independent {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧ KernelFamily φ V u ν :=
  by
    obtain ⟨ν,hν,hunique⟩ := critical_window φ W u
    obtain ⟨ρ,hρ,_⟩ := critical_window φ V u
    have he : ν = ρ := hν.independent hρ
    subst ρ
    exact ⟨ν,⟨hν,hρ⟩,fun η hη => hunique η hη.1⟩

theorem theorem_1_1_deterministic (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧
      (∀ m, QuadraticNonGaussian (ν m)) ∧ Function.Injective ν ∧
      ∀ {I : Type*} {l : Filter I} (i : I → Cutoff) (c : I → ℝ),
      Tendsto (fun j => (i j).ε) l (𝓝 0) →
      Tendsto (fun j => Cutoff.error u (i j)) l (𝓝 0) →
      (∀ m : ℝ, Tendsto (fun j => displacement φ W (i j) (c j)) l (𝓝 m) →
        ∀ t : ℝ, 0 < t →
        Tendsto (fun j => orderLaw t (physicalLaw φ W (i j) (c j))) l
          (𝓝 (orderLaw t (ν m)))) ∧
      (Tendsto (fun j => |displacement φ W (i j) (c j)|) l atTop →
        ∀ δ : ℝ, 0 < δ → Tendsto (fun j => (P : Measure Ω).real
          {ω | δ ≤ ‖to94 (kernel φ W (i j) (c j) ω)‖}) l (𝓝 0)) :=
  (theorem_1_1 φ W u).deterministic_choices

theorem distribution_corollary :
    ∃ μ : ProbabilityMeasure KernelDistribution.Space,
      Tendsto (KernelDistribution.push ∘ actual φ W ∘ centeredCutoff φ W) (𝓝[>] 0) (𝓝 μ) ∧
      KernelDistribution.NonGaussian μ ∧
      ∀ d, (μ : Measure KernelDistribution.Space) ≠ Measure.dirac d :=
  (theorem_1_1 φ W 0).distribution_corollary

theorem mass_difference (u : ℝ) :
    ∃ (c : ℝ) (J : ℕ → Fourier → ℝ), 0 < c ∧
      (∀ j, Continuous (J j)) ∧
      (∀ j z, |J j z| ≤ Real.exp (c * scale j / 2)) ∧
      (∀ j z w, |J j z - J j w| ≤ Real.exp (c * scale j / 2) * dist z w) ∧
      ∀ {ν : ℝ → Law}, KernelFamily φ W u ν →
      ∀ m₁ m₂, Tendsto (fun j =>
        (∫ z, J j z ∂(ν m₂ : Measure Fourier)) -
        (∫ z, J j z ∂(ν m₁ : Measure Fourier))) atTop (𝓝 (m₂-m₁)) :=
  by
    have hT := FixedMass.talenti_sharp_sobolev_four
    obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
    have hm := Trajectory.Chart.motion_complete φ V hT
    obtain ⟨q,⟨l⟩⟩ := hm.mass_estimates hT u
    let W' := Seed.copy V 0
    let S := Trajectory.scheme (q.model φ W') φ W' u
    let data := BL.localEstimates φ W' S l
    letI := levyProkhorov_complete Fourier
    refine ⟨data.rate,data.observable.J,data.positive,data.observable.continuous,
      data.observable.bound,data.observable.lip,?_⟩
    intro ν hν
    exact Critical.mass_difference data (hν.windowLimit.change_noise W')

#check @Critical.Paper.theorem_1_1
#check @Critical.Paper.theorem_1_1_deterministic
#print axioms FixedMass.talenti_sharp_sobolev_four
#print axioms Critical.Paper.theorem_1_1
#print axioms Critical.Paper.theorem_1_1_deterministic
#print axioms Critical.Paper.independent
#print axioms Critical.Paper.critical_window
#print axioms Critical.Paper.distribution_corollary
#print axioms Critical.Paper.mass_difference

end Critical.Paper
