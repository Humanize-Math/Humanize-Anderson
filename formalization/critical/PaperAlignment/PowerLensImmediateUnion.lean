import PaperAlignment.PowerLensContactUnion

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α G : Type} [MeasurableSpace α] [NormedAddCommGroup G]
  {μ : Measure α} {A H : ℝ} {S : Set α} {V : α → G}


theorem immediate_union {ι : Type} (I : Finset ι) (T : ι → Set α) {v o : ℕ}
    (hA : 0 < A) (hH : 0 ≤ H) (hI : (I.card:ℝ) ≤ A^o)
    (hv : AEStronglyMeasurable V μ)
    (hb : ∀ i ∈ I, MeasurableSet (T i) ∧
      Capped (μ.restrict (S ∩ T i)) 128 V ((A^(v+o))⁻¹*H)) :
    Bound (μ.restrict (S ∩ (⋃ i ∈ I, T i))) 128 V ((A^v)⁻¹*H) := by
  have hs : MeasurableSet (⋃ i ∈ I, T i) :=
    MeasurableSet.biUnion I.countable_toSet (fun i hi => (hb i hi).1)
  have hc : Bound (μ.restrict S) 128 ((⋃ i ∈ I, T i).indicator V) ((A^v)⁻¹*H) := by
    refine contact_union I T hA hH hI hv.restrict ?_
    intro i hi
    obtain ⟨ht,hc⟩ := hb i hi
    rw [Set.inter_comm,←Measure.restrict_restrict ht] at hc
    exact ⟨ht,(hc.bound hv.restrict.restrict).indicator ht⟩
  refine ⟨hc.pos,hv.restrict,?_⟩
  rw [Set.inter_comm,←Measure.restrict_restrict hs,←eLpNorm_indicator_eq_eLpNorm_restrict hs]
  exact hc.upper

end Critical.Shield.Method.Vary.Gauge.Board
end
