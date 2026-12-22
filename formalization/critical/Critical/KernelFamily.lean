import Critical.Terminal
import Critical.Reality
import Critical.FixedCenter

/-! A joint statement of the limiting laws with their quantitative mass
readout. The coordinate index (k,l) stands for the kernel frequency (k,-l).
Choose the order-16 law itself as the canonical probability space. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ}

/-- The probability laws, their real symmetric support and the
identification of different Sobolev realizations. -/
structure KernelFamily (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (ν : ℝ → Law) : Prop where
  windowLimit : WindowLimit φ W u ν
  finiteCenter : ∀ i : Cutoff, let w := weight (score ∘ physicalLaw φ W i)
    Integrable w ∧ Integrable (fun x => x * w x) ∧ 0 < ∫ x, w x
  nonconstant : ∀ m x, (ν m : Measure Fourier) ≠ Measure.dirac x
  support : ∀ m, ∀ᵐ x ∂(ν m : Measure Fourier), RealSymmetric x ∧
    ∀ t : ℝ, 0 < t → HasOrder t x
  orders : ∀ (t : ℝ) (ht : 0 < t), ∃ μ : ℝ → Law, Function.Injective μ ∧ ∀ m,
    Tendsto (physicalRealization φ W ht).law (window φ W u (𝓝 m)) (𝓝 (μ m)) ∧
    (∀ᵐ x ∂(μ m : Measure Fourier), RealSymmetric x) ∧
    ((∃ h : t ≤ 16, weaken (sub_nonneg.mpr h) (μ m) = ν m) ∨
     (∃ h : 16 ≤ t, μ m = weaken (sub_nonneg.mpr h) (ν m)))

theorem Theorem11.family (h : Theorem11 φ W u) :
    ∃! ν, KernelFamily φ W u ν := by
  obtain ⟨ν,hν,hne,hs,ho⟩ := h.common
  refine ⟨ν,⟨hν,physical_center_exists φ W,hne,fun m => (hν.real_symmetric m).and (hs m),?_⟩,
    fun ρ hρ => unique_law φ W hρ.windowLimit hν⟩
  intro t ht
  choose μ hμ using ho t ht
  let r := physicalRealization φ W ht
  refine ⟨μ,hν.injective_in_order r (fun m => (hμ m).1),fun m => ?_⟩
  exact ⟨(hμ m).1, r.limit_real_symmetric (hμ m).1, (hμ m).2⟩

theorem KernelFamily.independent {ν ρ : ℝ → Law}
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : ProbabilityMeasure Ξ}
    {W' : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)}
    (h : KernelFamily φ W u ν) (h' : KernelFamily φ W' u ρ) : ν = ρ :=
  unique_law_of_whiteNoiseLaw h.windowLimit h'.windowLimit

variable {K J : Type*} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
    [TopologicalSpace J] [CompactSpace J]
    {d : Model K}

/-- Strengthened conditional statement with the formula of §14. -/
theorem critical_window_main
    (h : Inputs d φ W u)
    (b : ∀ t : ℝ, 0 < t → t < 16 → Nonempty (Fine φ W u t J)) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧
      ∀ m₁ m₂, Tendsto (fun j => h.construction.localEstimates.observable.value j (ν m₂) -
        h.construction.localEstimates.observable.value j (ν m₁)) atTop (𝓝 (m₂-m₁)) := by
  letI := levyProkhorov_complete Fourier
  obtain ⟨ν,hν,hu⟩ := (theorem_1_1 h b).family
  exact ⟨ν,⟨hν,mass_difference h.construction.localEstimates hν.windowLimit⟩,
    fun ρ hρ => hu ρ hρ.1⟩
end Critical
