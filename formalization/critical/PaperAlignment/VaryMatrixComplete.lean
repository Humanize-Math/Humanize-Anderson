import PaperAlignment.ShapeMatrixPosition
import PaperAlignment.VaryLayerComplete

/-! The general kinetic matrix version, including every positive
Sobolev order, in the original mass and coupling coordinates. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))


theorem full_limit (u : ℝ) : AllOrders φ W u (Shape.laws φ W u) :=
  (Shape.matrix_limit φ W u).all_orders

theorem matrix_endpoint (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧
      (∀ m, QuadraticNonGaussian (ν m)) ∧ Function.Injective ν ∧
      ∀ p : ℕ → Frame, Window atTop u (fun n => (p n).i) (fun n => (p n).G) →
      ∀ c : ℕ → ℝ,
      (∀ m : ℝ, Tendsto (fun n => (c n - (p n).referenceMass φ W) / (p n).i.width)
          atTop (𝓝 m) →
        Tendsto (fun n => (p n).law φ W (c n)) atTop (𝓝 (ν m)) ∧
        ∀ t : ℝ, 0 < t →
        Tendsto (fun n => orderLaw t ((p n).law φ W (c n))) atTop (𝓝 (orderLaw t (ν m)))) ∧
      (Tendsto (fun n => |(c n - (p n).referenceMass φ W) / (p n).i.width|) atTop atTop →
        Tendsto (fun n => score ((p n).law φ W (c n))) atTop (𝓝 0) ∧
        ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (P : Measure Ω).real
          {ω | δ ≤ ‖to94 (kernel16 ((p n).value φ W (c n) ω))‖}) atTop (𝓝 0)) :=
  (full_limit φ W u).endpoint (Shape.family φ W u)

end Critical.VaryEndpoint
