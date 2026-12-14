import Mathlib.MeasureTheory.Constructions.Pi

/-! Selecting any distinct finite collection of fresh mark coordinates
preserves their independent product law. -/

open Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

theorem measurePreserving_pi_comp_embedding
    {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : I ↪ J) :
    MeasurePreserving (fun u : J → X ↦ fun i : I ↦ u (e i))
      (Measure.pi (fun _ : J ↦ μ)) (Measure.pi (fun _ : I ↦ μ)) := by
  classical
  let F (u : J → X) (i : I) := u (e i)
  have hF : Measurable F := measurable_pi_lambda _ fun i ↦ measurable_pi_apply (e i)
  refine ⟨hF,(Measure.pi_eq (fun s hs ↦ ?_)).symm⟩
  let g (j : J) : Set X := if hj : j ∈ range e then s (Classical.choose hj) else univ
  have hg (i : I) : g (e i) = s i := by
    have h : e i ∈ range e := mem_range_self i
    have hEq : Classical.choose h = i := e.injective (Classical.choose_spec h)
    dsimp only [g]
    rw [dif_pos h,hEq]
  have hEq : F ⁻¹' (univ.pi s) = univ.pi g := by
    ext u
    simp only [mem_preimage,mem_pi,mem_univ,true_implies]
    constructor
    · intro h j
      by_cases hj : j ∈ range e
      · rcases hj with ⟨i,rfl⟩
        rw [hg]
        exact h i
      · dsimp only [g]
        rw [dif_neg hj]
        exact mem_univ _
    · intro h i
      simpa only [hg,F] using h (e i)
  have hPi : MeasurableSet (univ.pi s) := MeasurableSet.pi countable_univ fun i _ ↦ hs i
  rw [Measure.map_apply hF hPi,hEq,Measure.pi_pi]
  let A : Finset J := Finset.univ.image e
  have hA (j : J) : j ∈ A ↔ j ∈ range e := by simp [A,Set.mem_range]
  calc
    _ = ∏ j ∈ A, μ (g j) := by
      symm
      refine Finset.prod_subset (fun _ _ ↦ Finset.mem_univ _) ?_
      intro j _ hj
      have h : j ∉ range e := fun h ↦ hj ((hA j).mpr h)
      dsimp only [g]
      rw [dif_neg h,measure_univ]
    _ = ∏ i : I, μ (g (e i)) := Finset.prod_image e.injective.injOn
    _ = _ := Finset.prod_congr rfl fun i _ ↦ congrArg μ (hg i)

end FixedMass
