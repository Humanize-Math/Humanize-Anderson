import PaperAlignment.WaveAverageTbudget
import PaperAlignment.WaveAverageSleg

/-! Removal of the two heat legs' radius factor and identification
of the centered, physically observed entries with the tape entries. -/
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


open MatrixSmoothing
variable {y : Contact (Space Ω) β} {R : ProbabilityMeasure (Space Ω)}
  {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (z : Waves.Kernel.Width y)
  (ht : z.t = σ*y.S) (ha : y.a.ω = matrixSymbol z.G)

include ht ha in
theorem physical_center {T : Space Ω → Tape j}
    (hentry : paperHeatEntry y hσ hu = K ∘ T) :
    z.centered R = centeredRead R T (unscaled (Real.sqrt y.S) K) ∘ T := by
  have hw : (Real.sqrt y.S)^6 = y.S^3 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt y.positive.le]
  have hz : ((y.S^3:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ y.positive.ne')
  have he (ω : Space Ω) (p : Edge) : z.raw ω p = unscaled (Real.sqrt y.S) K (T ω) p := by
    have hh := physical_raw hσ hu z ht ha ω p
    rw [hentry,Function.comp_apply] at hh
    rw [unscaled,hw,hh,inv_mul_cancel_left₀ hz]
  funext ω p
  simp only [Waves.Kernel.Width.centered,he,Function.comp_apply,centeredRead]

include ht ha in
theorem physical_budget {T : Space Ω → Tape j} (hentry : paperHeatEntry y hσ hu = K ∘ T)
    (h : ScaledKernel K (Real.sqrt y.S) A C c) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 < A)
    (hT : Measurable T) (hs : SpatialSplit (R : Measure (Space Ω)) T (A*Real.sqrt y.S))
    (hf : Stay.Covariant R y.unsmoothed)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : (∫ x, radialProfile (pairRate (c/Slots.span (Fin 2))) (Real.sqrt y.S) x) ≤
      D*(Real.sqrt y.S)^4)
    (hb : (∫ x, radialProfile (fourRate c) (Real.sqrt y.S) x) ≤ E*(Real.sqrt y.S)^4) :
    Waves.Kernel.Weighted R (z.centered R) (Real.sqrt y.S)
      (Slots.prefactor (Fin 2) A c*C^2 * amplification (c/Slots.span (Fin 2))*D^3) ∧
    connectedPrice R (z.centered R) ≤ Slots.prefactor (Fin 4) A c * (2*C)^4 * E^7 * y.S^2 := by
  obtain ⟨hl,hr⟩ := kernel_budget h (Real.sqrt_pos.mpr y.positive) hc hC hA hT hs
    (physical_center hσ hu z ht ha hentry) (z.field hf) hD hE hd hb
  rw [show (4:ℕ) = 2*2 by decide,pow_mul (Real.sqrt y.S),Real.sq_sqrt y.positive.le] at hr
  exact ⟨hl,hr⟩

end Critical.Shield.Reset.Comparison
end
