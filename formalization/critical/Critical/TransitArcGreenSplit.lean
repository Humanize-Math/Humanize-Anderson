import Critical.TransitArcGreenRefresh
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀} {hn : n ≤ m₀}
    {S T E U : Set α}

theorem refreshed_small (hm : m ≤ m₀) (hn : n ≤ m₀)
    (hi : Indep n m μ) (hs : MeasurableSet[n] S) (ht : MeasurableSet T)
    (he : MeasurableSet E) {F : Set (α × α)} {p q : ℝ} (hq : 0 ≤ q)
    (htp : μ.real T ≤ p/8) (hf : (law μ hm).real F ≤ q/8)
    (hu : ∀ V, MeasurableSet[n] V → μ.real (U ∩ V) ≤ p/16 * μ.real V + q/16)
    (hd : ∀ᵐ z ∂law μ hm, z ∉ F → z.1 ∉ U → z.2 ∉ U → z.1 ∈ E → z.2 ∈ T) :
    μ.real (E ∩ S) ≤ p/4 * μ.real S + q/4 := by
  have ha := refreshed_bound hm hn hi hs ht he (measurableSet_toMeasurable μ U)
    (F:=F) (hd.mono fun z hz hf' h₁ h₂ =>
      hz hf' (fun h => h₁ (subset_toMeasurable μ U h)) (fun h => h₂ (subset_toMeasurable μ U h)))
  have h₁ : μ.real (toMeasurable μ U) = μ.real U := by
    simp only [Measure.real,measure_toMeasurable]
  have h₂ : μ.real (toMeasurable μ U ∩ S) = μ.real (U ∩ S) := by
    simp only [Measure.real,Measure.measure_toMeasurable_inter (hn _ hs) (measure_ne_top μ U)]
  rw [h₁,h₂] at ha
  have hb := hu univ MeasurableSet.univ
  rw [inter_univ,measureReal_univ_eq_one,mul_one] at hb
  have hs₁ : μ.real S ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq measureReal_univ_eq_one
  refine ha.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add htp hb) (measureReal_nonneg (μ:=μ) (s:=S)),
    mul_le_mul_of_nonneg_left hs₁ hq,hu S hs,hf]

end Critical.Tangent.Even.Pieces.Twin
