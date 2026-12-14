import FixedMass.PoissonRealEnvelope

/-! Transporting conditional phase bounds from the realized mark table
back to the raw independent mark arrays. -/

open Function MeasureTheory Set

namespace FixedMass
noncomputable section

theorem norm_integral_le_of_measurePreserving_envelope
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {T : Ω → Ξ}
    (hT : MeasurePreserving T μ ν) {F : Ξ → ℂ} {E : Ξ → ℝ} {F₀ : Ω → ℂ} {E₀ : Ω → ℝ}
    (hF : Measurable F) (hE : Integrable E ν) (hE₀ : Integrable E₀ μ)
    (hEq : F₀ =ᵐ[μ] F ∘ T) (hLe : E ∘ T ≤ᵐ[μ] E₀)
    (hBound : ‖∫ u, F u ∂ν‖ ≤ ∫ u, E u ∂ν) :
    ‖∫ u, F₀ u ∂μ‖ ≤ ∫ u, E₀ u ∂μ := by
  have hFI : (∫ u, F (T u) ∂μ) = ∫ u, F u ∂ν := by
    rw [← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable hF.aestronglyMeasurable).symm
  have hEI : (∫ u, E (T u) ∂μ) = ∫ u, E u ∂ν := by
    rw [← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hE.aestronglyMeasurable)).symm
  have hET : Integrable (E ∘ T) μ := (hT.map_eq.symm ▸ hE).comp_measurable hT.measurable
  calc
    ‖∫ u, F₀ u ∂μ‖ = ‖∫ u, F u ∂ν‖ := by
      rw [integral_congr_ae hEq]
      change ‖∫ u, F (T u) ∂μ‖ = _
      rw [hFI]
    _ ≤ ∫ u, E u ∂ν := hBound
    _ = ∫ u, E (T u) ∂μ := hEI.symm
    _ ≤ ∫ u, E₀ u ∂μ := integral_mono_ae hET hE₀ hLe

end
end FixedMass
