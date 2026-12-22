import Critical.TangentSlotTwin
import Mathlib.Probability.Integration

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀} {hn : n ≤ m₀}
    {S T E U : Set α}

/-- The second configuration retains its law after disclosing information
in the first configuration independent of the retained sigma algebra. -/
theorem refreshed_product (hm : m ≤ m₀) (hn : n ≤ m₀)
    (hi : Indep n m μ) (hs : MeasurableSet[n] S) (ht : MeasurableSet T) :
    (law μ hm).real (S ×ˢ T) = μ.real S * μ.real T := by
  have hk : Measurable[m] (fun a => kernel μ hm a T) :=
    Kernel.measurable_coe (condExpKernel μ m) ht
  have he : (∫⁻ a, kernel μ hm a T ∂μ) = μ T := by
    rw [← setLIntegral_univ, ← Measure.compProd_apply_prod MeasurableSet.univ ht]
    change law μ hm (univ ×ˢ T) = _
    rw [diagonal μ hm (MeasurableSet.univ.prod ht)]
    simp
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    hn hm hi ((measurable_const (a:=(1:ℝ≥0∞))).indicator hs) hk
  have hmS : MeasurableSet S := hn _ hs
  have hi' : (fun a => S.indicator (fun _ => (1:ℝ≥0∞)) a * kernel μ hm a T) =
      S.indicator (fun a => kernel μ hm a T) := by
    funext a
    by_cases ha : a ∈ S <;> simp [ha]
  rw [hi'] at h
  rw [lintegral_indicator hmS,lintegral_indicator hmS,he,setLIntegral_const,one_mul] at h
  unfold Measure.real
  rw [law,Measure.compProd_apply_prod hmS ht,h,ENNReal.toReal_mul]

end Critical.Tangent.Even.Pieces.Twin
