import Critical.SpectralBands

/-! End-to-end implication from finite local and spectral estimates. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {K X : Type*} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
    [MetricSpace X] [CompleteSpace X] {e : X ≃ₜ Law} {S : Scheme Cutoff K X}
    {u : ℝ} {U V Z : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace Z] {Q : ProbabilityMeasure U}

/-- The conditional main theorem. The two inputs are estimates for the actual
terminal inverse and the operators used for finite-scale comparisons. -/
theorem critical_window_of_spectral_estimates (h : Construction φ W e S u Q V)
    (b : ∀ t : ℝ, 0 < t → t < 16 → SpectralBands φ W e u t Z) :
    Theorem11 φ W u :=
  theorem_1_1_of_construction φ W e S h
    (fun t ht ht' => (b t ht ht').estimates ht h.metric)

/-- One family for all terminal sequences, including the readout identity
and simultaneous membership on the canonical H⁻¹⁶ probability space. -/
theorem main_with_readout (h : Construction φ W e S u Q V)
    (b : ∀ t : ℝ, 0 < t → t < 16 → SpectralBands φ W e u t Z) :
    ∃ ν, WindowLimit φ W u ν ∧
      (∀ m x, (ν m : Measure Fourier) ≠ Measure.dirac x) ∧
      (∀ m, ∀ᵐ x ∂(ν m : Measure Fourier), ∀ t : ℝ, 0 < t → HasOrder t x) ∧
      (∀ (t : ℝ) (ht : 0 < t) (m : ℝ), ∃ μ : Law,
        Tendsto (physicalRealization φ W ht).law (window φ W u (𝓝 m)) (𝓝 μ) ∧
        ((∃ h : t ≤ 16, weaken (sub_nonneg.mpr h) μ = ν m) ∨
         (∃ h : 16 ≤ t, μ = weaken (sub_nonneg.mpr h) (ν m)))) ∧
      ∀ m₁ m₂, Tendsto (fun j => h.localEstimates.observable.value j (ν m₂) -
        h.localEstimates.observable.value j (ν m₁)) atTop (𝓝 (m₂-m₁)) := by
  obtain ⟨ν,hν,hne,hs,ht⟩ := (critical_window_of_spectral_estimates h b).common
  exact ⟨ν,hν,hne,hs,ht,mass_difference h.localEstimates hν⟩
end Critical
