import PaperAlignment.Unconditional
import PaperAlignment.NativeFull
import PaperAlignment.ReadoutComplete
import PaperAlignment.SmoothEquivalence

/-! Theorem 1.1 in the deterministic formulation with the actual mass
observable, and the distribution corollary on native C∞ tests. -/
noncomputable section
namespace Critical.Paper
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass Critical.Native
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000

variable (φ : UnitTorusMollifier)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem main (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧
      PaperMassRecovery ν ∧ Function.Injective ν ∧
      (∀ m, QuadraticNonGaussian (ν m) ∧ Native.NonGaussian (Native.push (ν m))) ∧
      ∀ {I : Type*} {l : Filter I} (i : I → Cutoff) (c : I → ℝ),
      Tendsto (fun j => (i j).ε) l (𝓝 0) →
      Tendsto (fun j => 2 * Real.pi ^ 2 * Real.log (1 / (i j).ε) / (i j).strength ^ 2 -
        (Real.log (1 / (i j).ε) + 21/32 * Real.log (Real.log (1 / (i j).ε)) + u)) l (𝓝 0) →
      (∀ m : ℝ, Tendsto (fun j => Real.log (1 / (i j).ε) ^ (1/4 : ℝ) * (c j - referenceMass φ W (i j))) l (𝓝 m) →
        ∀ t : ℝ, 0 < t →
        Tendsto (fun j => orderLaw t (physicalLaw φ W (i j) (c j))) l
          (𝓝 (orderLaw t (ν m)))) ∧
      (Tendsto (fun j => |Real.log (1 / (i j).ε) ^ (1/4 : ℝ) * (c j - referenceMass φ W (i j))|) l atTop →
        ∀ δ : ℝ, 0 < δ → Tendsto (fun j => (P : Measure Ω).real
          {ω | δ ≤ ‖to94 (kernel φ W (i j) (c j) ω)‖}) l (𝓝 0)) := by
  obtain ⟨ν,⟨hν,hr⟩,_⟩ := critical_window_paper_readout φ W u
  obtain ⟨ρ,⟨hρ,hg,hi,ht⟩,_⟩ := theorem_1_1_deterministic φ W u
  have he := unique_law φ W hν.windowLimit hρ.windowLimit
  subst ρ
  exact ⟨ν,⟨hν,hr,hi,fun m => ⟨hg m, Native.nonGaussian (hg m)⟩,ht⟩,
    fun η hη => unique_law φ W hη.1.windowLimit hν.windowLimit⟩

theorem distribution_native :
    ∃ μ : ProbabilityMeasure Native.Space,
      Tendsto (Native.push ∘ actual φ W ∘ centeredCutoff φ W) (𝓝[>] 0) (𝓝 μ) ∧
        Native.NonGaussian μ ∧ ∀ d, (μ : Measure Native.Space) ≠ Measure.dirac d :=
  Native.of_window φ W (theorem_1_1 φ W 0)

#check @Critical.Paper.main
#check @Critical.Paper.distribution_native
#print axioms Critical.Paper.main
#print axioms Critical.Paper.distribution_native
end Critical.Paper
