import Critical.DeterministicChoices
import Critical.PaperTheorem
import Critical.Corollary

noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable (φ : UnitTorusMollifier)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- Theorem 1.1 in the deterministic parameter formulation of the manuscript. -/
theorem theorem_1_1_deterministic (hT : TalentiSharpSobolev4) (u : ℝ) :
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
  (theorem_1_1_complete φ W hT u).deterministic_choices

/-- Section 1.3, the existence assertion at the reciprocal tuning. -/
theorem distribution_corollary_complete (hT : TalentiSharpSobolev4) :
    ∃ μ : ProbabilityMeasure KernelDistribution.Space,
      Tendsto (KernelDistribution.push ∘ actual φ W ∘ centeredCutoff φ W) (𝓝[>] 0) (𝓝 μ) ∧
      KernelDistribution.NonGaussian μ ∧
      ∀ d, (μ : Measure KernelDistribution.Space) ≠ Measure.dirac d :=
  (theorem_1_1_complete φ W hT 0).distribution_corollary

end Critical
