import FixedMass.PhysicalMarkedPairSplit
import Critical.AlarmForceFubini

/-! The two possible binary attachments of a product at a three-point
cumulant. We keep the original argument order in each daughter. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass
open scoped Classical
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)

private abbrev Rest := {i : Fin 3 // i ∈ ({1,2} : Finset (Fin 3))}

private def singleIndex : Option Rest ≃ Fin 3 where
  toFun j := j.elim 0 Subtype.val
  invFun := ![none,some ⟨1,by decide⟩,some ⟨2,by decide⟩]
  left_inv j := by
    rcases j with _ | ⟨i,hi⟩
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl
  right_inv j := by fin_cases j <;> rfl

private def doubleIndex : Option (Option Rest) ≃ Fin 4 where
  toFun j := j.elim 0 (fun k => k.elim 1 (fun i => i.1.castSucc+1))
  invFun := ![none,some none,some (some ⟨1,by decide⟩),some (some ⟨2,by decide⟩)]
  left_inv j := by
    rcases j with _ | (_ | ⟨i,hi⟩)
    · rfl
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl
  right_inv j := by fin_cases j <;> rfl

theorem single_triple (X : Fin 3 → Z → ℂ) (L : Z → ℂ) :
    oneRootOrderedCumulant μ X L {1,2} = uvOrderedCumulant μ ![L,X 1,X 2] := by
  have he : (fun j : Option Rest => j.elim L (fun i => X i.1)) = ![L,X 1,X 2] ∘ singleIndex := by
    funext j
    rcases j with _ | ⟨i,hi⟩
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl
  unfold oneRootOrderedCumulant
  rw [he,uvOrderedCumulant_reindex]

theorem double_four (X : Fin 3 → Z → ℂ) (L R : Z → ℂ) :
    twoRootOrderedCumulant μ X L R {1,2} = uvOrderedCumulant μ ![L,R,X 1,X 2] := by
  have he : (fun j : Option (Option Rest) => j.elim L (fun k => k.elim R (fun i => X i.1))) =
      ![L,R,X 1,X 2] ∘ doubleIndex := by
    funext j
    rcases j with _ | (_ | ⟨i,hi⟩)
    · rfl
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl
  unfold twoRootOrderedCumulant
  rw [he,uvOrderedCumulant_reindex]

theorem orderedCumulantSplitSource_fin_three (X : Fin 3 → Z → ℂ) (L R : Z → ℂ) :
    orderedCumulantSplitSource μ X 0 L R =
      uvOrderedCumulant μ ![L,R,X 1,X 2] +
      (∫ z, L z ∂μ) * uvOrderedCumulant μ ![R,X 1,X 2] +
      uvOrderedCumulant μ ![L,X 1,X 2] * (∫ z, R z ∂μ) +
      uvOrderedCumulant μ ![L,X 1] * uvOrderedCumulant μ ![R,X 2] +
      uvOrderedCumulant μ ![L,X 2] * uvOrderedCumulant μ ![R,X 1] := by
  have hr : hierarchyRemaining (0 : Fin 3) = {1,2} := by
    ext i
    fin_cases i <;> simp [hierarchyRemaining]
  have hp : ({1,2} : Finset (Fin 3)).powerset = {∅,{1},{2},{1,2}} := by decide
  unfold orderedCumulantSplitSource
  rw [hr,double_four,hp,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  rw [show (fun a b : Fin 3 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 3)) from Subsingleton.elim _ _]
  rw [Finset.sdiff_empty,Finset.sdiff_self,
    show ({1,2} : Finset (Fin 3)) \ {1} = {2} by decide,
    show ({1,2} : Finset (Fin 3)) \ {2} = {1} by decide]
  simp only [single_triple,oneRootOrderedCumulant_empty_eq_mean,
    oneRootOrderedCumulant_singleton_eq_pair]
  ring

end Critical.Shield.Alarm.Mass.Force
