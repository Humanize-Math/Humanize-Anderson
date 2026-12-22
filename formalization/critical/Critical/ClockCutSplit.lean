import Critical.ClockCutIndex

/-! One joined term, two singleton terms and six quadratic-cubic products. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass
open scoped Classical
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)


theorem orderedCumulantSplitSource_fin_four (X : Fin 4 → Z → ℂ) (L R : Z → ℂ) :
    orderedCumulantSplitSource μ X 0 L R =
      uvOrderedCumulant μ ![L,R,X 1,X 2,X 3] +
      (∫ z, L z ∂μ) * uvOrderedCumulant μ ![R,X 1,X 2,X 3] +
      uvOrderedCumulant μ ![L,X 1,X 2,X 3] * (∫ z, R z ∂μ) +
      uvOrderedCumulant μ ![L,X 1] * uvOrderedCumulant μ ![R,X 2,X 3] +
      uvOrderedCumulant μ ![L,X 2] * uvOrderedCumulant μ ![R,X 1,X 3] +
      uvOrderedCumulant μ ![L,X 3] * uvOrderedCumulant μ ![R,X 1,X 2] +
      uvOrderedCumulant μ ![R,X 1] * uvOrderedCumulant μ ![L,X 2,X 3] +
      uvOrderedCumulant μ ![R,X 2] * uvOrderedCumulant μ ![L,X 1,X 3] +
      uvOrderedCumulant μ ![R,X 3] * uvOrderedCumulant μ ![L,X 1,X 2] := by
  have hr : hierarchyRemaining (0 : Fin 4) = {1,2,3} := by
    ext i
    fin_cases i <;> simp [hierarchyRemaining]
  have hp : ({1,2,3} : Finset (Fin 4)).powerset =
      {∅,{1},{2},{3},{1,2},{1,3},{2,3},{1,2,3}} := by decide
  unfold orderedCumulantSplitSource
  rw [hr,double_five,hp,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  rw [show (fun a b : Fin 4 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 4)) from Subsingleton.elim _ _]
  rw [Finset.sdiff_empty,Finset.sdiff_self,
    show ({1,2,3} : Finset (Fin 4)) \ {1} = {2,3} by decide,
    show ({1,2,3} : Finset (Fin 4)) \ {2} = {1,3} by decide,
    show ({1,2,3} : Finset (Fin 4)) \ {3} = {1,2} by decide,
    show ({1,2,3} : Finset (Fin 4)) \ {1,2} = {3} by decide,
    show ({1,2,3} : Finset (Fin 4)) \ {1,3} = {2} by decide,
    show ({1,2,3} : Finset (Fin 4)) \ {2,3} = {1} by decide]
  simp only [single_four,single_pair_slots μ X _ 1 2 (by decide),
    single_pair_slots μ X _ 1 3 (by decide),single_pair_slots μ X _ 2 3 (by decide),
    oneRootOrderedCumulant_empty_eq_mean,oneRootOrderedCumulant_singleton_eq_pair]
  ring

end Critical.Shield.Alarm.Mass.Force

