import Critical.AnnulusProjectSource

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
set_option maxHeartbeats 150000

/-- An exceptional set may be pulled to another realization of a record
without choosing one point in each good fibre measurably. -/
theorem record_fibres {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] [AddGroup E] [MeasurableSingletonClass E] [MeasurableSub₂ E]
    [StandardBorelSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {T : X → E} {F : Y → E}
    (ht : Measurable T) (hf : Measurable F) (hl : ν.map F = μ.map T)
    {A : Set X} (ha : MeasurableSet A) :
    ∃ B, MeasurableSet B ∧ ν.real B ≤ μ.real A ∧ ∀ y ∉ B, ∃ x ∉ A, T x = F y := by
  let a := Rebuild.create μ ht
  let D := {e : E | ¬ ∃ x ∉ A, T x = e}
  have hh : μ.map T D ≤ μ A := by
    calc
      μ.map T D = ((μ.map T).prod coin) (D ×ˢ univ) := by
        rw [Measure.prod_prod,measure_univ,mul_one]
      _ ≤ ((μ.map T).prod coin) (a.restore ⁻¹' A) := by
        apply measure_mono_ae
        filter_upwards [a.value] with x hx hx'
        by_contra hn
        exact hx'.1 ⟨_,hn,hx⟩
      _ = μ A := a.law.measure_preimage ha.nullMeasurableSet
  let D' := toMeasurable (μ.map T) D
  have hd : MeasurableSet D' := measurableSet_toMeasurable _ _
  refine ⟨F ⁻¹' D',hf hd,?_,?_⟩
  · have hs : ν (F ⁻¹' D') ≤ μ A := by
      rw [← Measure.map_apply hf hd,hl,show μ.map T D' = μ.map T D from measure_toMeasurable _]
      exact hh
    exact ENNReal.toReal_mono (measure_ne_top _ _) hs
  · intro y hy
    exact Classical.byContradiction fun hn => hy (subset_toMeasurable _ D hn)

end Critical.Tangent.Cylindrical
