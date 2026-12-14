import FixedMass.InitialGaussianCumulants
import FixedMass.KernelVarianceIntegral
import FixedMass.QuadraticTightnessNoiseHeat

/-! Identification of the Gaussian initialization with evaluations of the
same white noise at the literal heat-smoothed tests. -/

open Filter Function MeasureTheory PAM4D

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalInitialLinearHeatCumulant_eq_zero {Ω : Type*} {V : Type} [MeasurableSpace Ω]
    [Fintype V] [LinearOrder V] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (g : ℝ) (root : V) (x y : V → UnitTorus)
    (hCard : 3 ≤ Fintype.card V) :
    uvOrderedCumulant P (fun i ω ↦ ((physicalHeatSmoothedKernel ht
      (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x i,y i)).re : ℂ)) = 0 := by
  let f (i : V) : Lp ℝ 2 (volume : Measure UnitTorus) :=
    ∫ z, unitHeatNoiseTest ht (x i) (y i) z • φ.test hε z
  have hSlot (i : V) :
      (fun ω ↦ ((physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω))
        (x i,y i)).re : ℂ)) =ᵐ[P] fun ω ↦ (g : ℂ) * (W.evaluate (f i) ω : ℂ) := by
    filter_upwards [ae_physicalHeatSmoothed_microscopicNoise_eq_evaluate W φ hε ht g (x i) (y i)] with ω hω
    exact (congrArg (fun z : ℝ ↦ (z : ℂ)) hω).trans (Complex.ofReal_mul _ _)
  rw [uvOrderedCumulant_congr_ae _ _ hSlot, uvOrderedCumulant_mul_slots,
    gaussianLinear_uvOrderedCumulant_eq_zero W root f hCard,mul_zero]

end FixedMass
