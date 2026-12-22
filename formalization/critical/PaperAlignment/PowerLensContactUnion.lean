import PaperAlignment.PowerLensContactCost

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α G : Type} [MeasurableSpace α] [NormedAddCommGroup G]
  {μ : Measure α} {A H : ℝ} {S : Set α} {V : α → G}

theorem contact_union {ι : Type} (I : Finset ι) (T : ι → Set α) {v o : ℕ}
    (hA : 0 < A) (hH : 0 ≤ H) (hI : (I.card:ℝ) ≤ A^o)
    (hv : AEStronglyMeasurable V μ)
    (hb : ∀ i ∈ I, MeasurableSet (T i) ∧ Bound μ 128 ((T i).indicator V) ((A^(v+o))⁻¹*H)) :
    Bound μ 128 ((⋃ i ∈ I, T i).indicator V) ((A^v)⁻¹*H) := by
  classical
  have hs : MeasurableSet (⋃ i ∈ I, T i) :=
    MeasurableSet.biUnion I.countable_toSet (fun i hi => (hb i hi).1)
  have ht := Bound.uniform_sum (T:=fun i z => ‖(T i).indicator V z‖)
    (by decide : 128 ≠ 0) I (fun i hi => (hb i hi).2.norm)
  refine (ht.major (hv.indicator hs) ?_).mono ?_
  · refine .of_forall fun z => ?_
    by_cases hz : z ∈ ⋃ i ∈ I, T i
    · rw [indicator_of_mem hz,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
      obtain ⟨i,hi,hz⟩ := Set.mem_iUnion₂.mp hz
      have hh := Finset.single_le_sum (f:=fun i => ‖(T i).indicator V z‖)
        (fun _ _ => norm_nonneg _) hi
      simpa only [indicator_of_mem hz] using hh
    · rw [indicator_of_not_mem hz,norm_zero]
      exact norm_nonneg _
  · refine (mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ (A^(v+o))⁻¹*H)).trans ?_
    rw [pow_add]
    exact le_of_eq (by field_simp; ring)

end Critical.Shield.Method.Vary.Gauge.Board
end

