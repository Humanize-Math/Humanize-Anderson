import Critical.CommonSample
import Critical.KernelFamily

noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {φ : UnitTorusMollifier}
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

/-- Both asymptotic alternatives for arbitrary deterministic choices.
The same limiting family works for all positive Sobolev orders. -/
theorem Theorem11.deterministic_choices {u : ℝ} (h : Theorem11 φ W u) :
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
          {ω | δ ≤ ‖to94 (kernel φ W (i j) (c j) ω)‖}) l (𝓝 0)) := by
  obtain ⟨ν,hν,hunique⟩ := h.family
  obtain ⟨ρ,hρ,ho⟩ := h
  have he := unique_law φ W hν.windowLimit hρ
  subst ρ
  refine ⟨ν,⟨hν,hρ.nonGaussian,hρ.distinct,?_⟩,fun η hη => hunique η hη.1⟩
  intro I l i c hε hy
  exact ⟨fun m hm t ht => (ho t ht).follow ht i c hε hy hm,
    fun hm δ hd => follow_escape φ W hρ i c hε hy hm hd⟩

end Critical
