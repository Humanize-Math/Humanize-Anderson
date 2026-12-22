import PaperAlignment.Unconditional
import PaperAlignment.VaryEndpointRayConclusion

/-! No external input for varying positive scalar multiples of I.
The theorem retains the law for the full inverse kernel, the original
finite-cutoff weight, all positive Sobolev orders, and escape. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem scalar_endpoint (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧
      (∀ m, QuadraticNonGaussian (ν m)) ∧ Function.Injective ν ∧
      ∀ p : ℕ → Frame, Ray p u →
      ∀ c : ℕ → ℝ,
      (∀ m : ℝ, Tendsto (fun n => (c n - (p n).referenceMass φ W) / (p n).i.width)
          atTop (𝓝 m) →
        Tendsto (fun n => (p n).law φ W (c n)) atTop (𝓝 (ν m)) ∧
        ∀ t : ℝ, 0 < t →
        Tendsto (fun n => orderLaw t ((p n).law φ W (c n))) atTop (𝓝 (orderLaw t (ν m)))) ∧
      (Tendsto (fun n => |(c n - (p n).referenceMass φ W) / (p n).i.width|) atTop atTop →
        Tendsto (fun n => score ((p n).law φ W (c n))) atTop (𝓝 0) ∧
        ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (P : Measure Ω).real
          {ω | δ ≤ ‖to94 (kernel16 ((p n).value φ W (c n) ω))‖}) atTop (𝓝 0)) := by
  obtain ⟨ν,hν,hunique⟩ := Paper.critical_window φ W u
  refine ⟨ν,⟨hν,hν.windowLimit.nonGaussian,hν.windowLimit.distinct,?_⟩,
    fun ρ hρ => hunique ρ hρ.1⟩
  intro p r c
  exact ⟨fun _ hm => ⟨r.moving hν hm,fun _ ht => r.orders hν hm ht⟩,
    fun he => ⟨r.escape hν he,fun _ hd => r.escape_probability hν he hd⟩⟩

end Critical.VaryEndpoint
