import FixedMass.PhysicalScreeningReordering
import FixedMass.PhysicalCandidateScheduleBound

/-! The geometric rare-candidate score uses actual pre-stage energies
and counts all candidate multiplicities after grouping by region. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalRareCountReordering_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningOnProduct_operator_eq_of_sameEntries
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω) (a b : Fin n → UnitTorusCandidate) (h : ∀ i, (a i).sameEntries (b i)) :
    (physicalScreeningOnProduct m hm U q).operator (p,a) =
      (physicalScreeningOnProduct m hm U q).operator (p,b) := by
  unfold physicalScreeningOnProduct
  exact physicalScreeningPath_ofFn_operator_eq_of_sameEntries m hm _ _ _ _ (p,a) (p,b)
    (fun _ ↦ rfl) h (fun _ ↦ rfl)

theorem physicalLastRareCandidateCount_eq_of_reordering
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (E : Set UnitTorus) (p : Ω) (a b : Fin (n+1) → UnitTorusCandidate)
    (hEntries : ∀ i : Fin n, (a (Fin.castSucc i)).sameEntries (b (Fin.castSucc i)))
    (hSum : ∀ F : UnitTorus × ℝ → ℝ,
      (∑ i : Fin (a (Fin.last n)).1, F ((a (Fin.last n)).2 i)) =
        ∑ i : Fin (b (Fin.last n)).1, F ((b (Fin.last n)).2 i)) :
    physicalLastRareCandidateCount m hm U q E (p,a) =
      physicalLastRareCandidateCount m hm U q E (p,b) := by
  classical
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  let r := q (Fin.last n)
  have hOp : V.operator (p,a ∘ Fin.castSucc) = V.operator (p,b ∘ Fin.castSucc) :=
    physicalScreeningOnProduct_operator_eq_of_sameEntries m hm U (q ∘ Fin.castSucc) p
      (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) hEntries
  have hEnergy : screeningEnergy m hm r V (p,a ∘ Fin.castSucc) =
      screeningEnergy m hm r V (p,b ∘ Fin.castSucc) := by
    unfold screeningEnergy
    rw [hOp]
  change (∑ i : Fin (a (Fin.last n)).1, if ((a (Fin.last n)).2 i).1 ∈ E ∧
      screeningEnergy m hm r V (p,a ∘ Fin.castSucc) ((a (Fin.last n)).2 i).1 < 5*r.delta then 1 else 0) =
    ∑ i : Fin (b (Fin.last n)).1, if ((b (Fin.last n)).2 i).1 ∈ E ∧
      screeningEnergy m hm r V (p,b ∘ Fin.castSucc) ((b (Fin.last n)).2 i).1 < 5*r.delta then 1 else 0
  simp_rw [hEnergy]
  exact hSum fun c ↦ if c.1 ∈ E ∧ screeningEnergy m hm r V (p,b ∘ Fin.castSucc) c.1 < 5*r.delta
    then 1 else 0

theorem physicalScheduleRareCandidateCount_eq_of_reordering
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (r : ℝ) (E : Set UnitTorus) (p : Ω) (a b : Fin n → UnitTorusCandidate)
    (hEntries : ∀ i, (a i).sameEntries (b i))
    (hSum : ∀ i, ∀ F : UnitTorus × ℝ → ℝ,
      (∑ j : Fin (a i).1, F ((a i).2 j)) = ∑ j : Fin (b i).1, F ((b i).2 j)) :
    physicalScheduleRareCandidateCount m hm U q r E (p,a) =
      physicalScheduleRareCandidateCount m hm U q r E (p,b) := by
  unfold physicalScheduleRareCandidateCount
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (((q i).radius/r)^2 * ·)
  let e (j : Fin (i.1+1)) : Fin n := ⟨j.1,j.2.trans_le (Nat.succ_le_of_lt i.2)⟩
  change physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) E (p,a ∘ e) =
    physicalLastRareCandidateCount m hm U (physicalStagePrefix q i) E (p,b ∘ e)
  exact physicalLastRareCandidateCount_eq_of_reordering m hm U (physicalStagePrefix q i) E p
    (a ∘ e) (b ∘ e) (fun j ↦ hEntries (e (Fin.castSucc j))) (hSum (e (Fin.last i.1)))

end FixedMass
