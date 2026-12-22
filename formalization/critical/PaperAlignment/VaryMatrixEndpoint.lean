import PaperAlignment.VaryEndpointScalar
import PaperAlignment.VaryEndpointLimit

/-! Escape in probability for the original inverse, and all positive
orders in a single statement for the physical varying matrices. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))


variable {φ W} {p : ℕ → Frame} {c : ℕ → ℝ} {ν : ℝ → Law} {u : ℝ}

theorem Limit.escape_probability (h : Limit φ W u ν)
    (hw : Window atTop u (fun n => (p n).i) (fun n => (p n).G))
    (hc : Tendsto (fun n => |(c n - (p n).referenceMass φ W) / (p n).i.width|) atTop atTop)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (P : Measure Ω).real
      {x | δ ≤ ‖to94 (kernel16 ((p n).value φ W (c n) x))‖}) atTop (𝓝 0) := by
  have he := Critical.escape_probability (μ := fun n => (p n).law φ W (c n)) (h.escape (p := p) (c := c) hw hc) hd
  have hm : MeasurableSet {x : Fourier | δ ≤ ‖to94 x‖} :=
    measurableSet_le measurable_const (lower_continuous _).norm.measurable
  refine he.congr' (.of_forall fun n => ?_)
  have hk : Measurable (fun x => kernel16 ((p n).value φ W (c n) x)) :=
    ((p n).point (c n)).original_measurable φ W
  rw [Measure.real,← (p n).law_eq φ W (c n),Measure.map_apply hk hm]
  rfl


theorem AllOrders.endpoint (h : AllOrders φ W u ν) (hν : KernelFamily φ W u ν) :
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
          {ω | δ ≤ ‖to94 (kernel16 ((p n).value φ W (c n) ω))‖}) atTop (𝓝 0)) := by
  obtain ⟨ν',hν',hunique⟩ := Paper.critical_window φ W u
  refine ⟨ν,⟨hν,hν.windowLimit.nonGaussian,hν.windowLimit.distinct,?_⟩,
    fun ρ hρ => (hunique ρ hρ.1).trans (hunique ν hν).symm⟩
  intro p hw c
  exact ⟨fun _ hm => ⟨h.moving hw hm,h.orders hw hm⟩,
    fun he => ⟨h.escape hw he,fun _ hd => h.toLimit.escape_probability hw he hd⟩⟩

end Critical.VaryEndpoint
