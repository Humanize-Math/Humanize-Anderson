import PaperAlignment.WaveAverageTape

/-! Integrated covariance and connected four-point estimates on the
same probability space. No quantitative one-point moments are needed. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Stay.Source.EndpointKernel Cluster
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
  {j : ℕ} {N β w A C c B : ℝ} {a : Setup β}
  {K : Tape j → Edge → ℂ}


theorem kernel_budget {T : Ξ → Tape j} (h : ScaledKernel K w A C c)
    (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A) (ht : Measurable T)
    (hs : SpatialSplit (Q : Measure Ξ) T (A*w))
    {V : Ξ → Edge → ℂ} (he : V = centeredRead Q T (unscaled w K) ∘ T)
    (hf : Waves.Kernel.Field Q V)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : (∫ x, radialProfile (pairRate (c/Slots.span (Fin 2))) w x) ≤ D*w^4)
    (hb : (∫ x, radialProfile (fourRate c) w x) ≤ E*w^4) :
    Waves.Kernel.Weighted Q V w
      (Slots.prefactor (Fin 2) A c*C^2 * amplification (c/Slots.span (Fin 2))*D^3) ∧
    connectedPrice Q V ≤ Slots.prefactor (Fin 4) A c * (2*C)^4 * E^7 * w^4 := by
  subst V
  have hh := h.undo hw
  refine ⟨wave_weighted_integral hf (div_pos hc (Slots.span_pos _)) hw
    (mul_nonneg (Slots.prefactor_nonneg _ _ _) (sq_nonneg _)) hD hd ?_,
    price_from_locality hh hw hc hC ha ht hs hE hb⟩
  intro p
  rw [centered_cov hh hw hc (by positivity) ht]
  refine (hh.falls hw hc (by positivity) ha ht hs p).trans_eq ?_
  rw [div_pow,←mul_div_assoc,←pow_mul]

end Critical.Shield.Reset.Comparison
end
