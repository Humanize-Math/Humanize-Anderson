import Critical.TransitArcGreenTwin

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀} {hn : n ≤ m₀}
    {S T E U : Set α}

/-- Charge a fault on the pair only once. An activation is paid either in
the original configuration on S, or independently of S after refreshing. -/
theorem refreshed_bound (hm : m ≤ m₀) (hn : n ≤ m₀)
    (hi : Indep n m μ) (hs : MeasurableSet[n] S) (ht : MeasurableSet T)
    (he : MeasurableSet E) (hu : MeasurableSet U) {F : Set (α × α)}
    (hd : ∀ᵐ z ∂law μ hm, z ∉ F → z.1 ∉ U → z.2 ∉ U → z.1 ∈ E → z.2 ∈ T) :
    μ.real (E ∩ S) ≤ μ.real S * (μ.real T + μ.real U) + μ.real (U ∩ S) +
      (law μ hm).real F := by
  let ν := law μ hm
  have pr {V : Set α} (hv : MeasurableSet V) : ν.real (Prod.fst ⁻¹' V) = μ.real V := by
    rw [← map_measureReal_apply measurable_fst hv]
    exact congrArg (fun v : Measure α => v.real V) (first μ hm).map_eq
  have hs' : MeasurableSet S := hn _ hs
  have hb : (Prod.fst ⁻¹' (E ∩ S) : Set (α × α)) ≤ᵐ[ν]
      (((S ×ˢ (T ∪ U)) ∪ Prod.fst ⁻¹' (U ∩ S)) ∪ F : Set (α × α)) := by
    filter_upwards [hd] with z hz
    rintro ⟨he',hs₀⟩
    by_cases hf : z ∈ F
    · exact .inr hf
    by_cases hu₁ : z.1 ∈ U
    · exact .inl (.inr ⟨hu₁,hs₀⟩)
    by_cases hu₂ : z.2 ∈ U
    · exact .inl (.inl ⟨hs₀,.inr hu₂⟩)
    exact .inl (.inl ⟨hs₀,.inl (hz hf hu₁ hu₂ he')⟩)
  rw [← pr (he.inter hs')]
  refine (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hb)).trans ?_
  refine (measureReal_union_le (μ:=ν) _ _).trans (add_le_add ?_ le_rfl)
  refine (measureReal_union_le (μ:=ν) _ _).trans ?_
  rw [pr (hu.inter hs'),show ν.real (S ×ˢ (T ∪ U)) = _ from
    refreshed_product hm hn hi hs (ht.union hu)]
  exact add_le_add (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) measureReal_nonneg) le_rfl

end Critical.Tangent.Even.Pieces.Twin
