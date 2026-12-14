import FixedMass.ScreeningPeriodicGrid

/-! Uniformly many colours suffice for separated screening blocks on the
physical periodic grid. -/

open Function PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem exists_colouring_of_card_neighbours {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → I → Prop) [DecidableRel A] (hA : Symmetric A) (hSelf : Irreflexive A)
    {K : ℕ} (hK : 0 < K) (hCount : ∀ i, (Finset.univ.filter (A i)).card < K) :
    ∃ c : I → Fin K, ∀ i j, A i j → c i ≠ c j := by
  have h (S : Finset I) : ∃ c : I → Fin K, ∀ i ∈ S, ∀ j ∈ S, A i j → c i ≠ c j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ ⟨0,hK⟩,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨c,hc⟩ := ih
      let used := (S.filter (A i)).image c
      have hUsed : used.card < K := (Finset.card_image_le).trans_lt
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans_lt (hCount i))
      obtain ⟨b,hb⟩ : ∃ b : Fin K, b ∉ used := by
        by_contra! hAll
        have hSub : Finset.univ ⊆ used := fun j _ ↦ hAll j
        exact (not_le_of_gt hUsed) (by simpa using Finset.card_le_card hSub)
      refine ⟨Function.update c i b,?_⟩
      intro j hj k hk hjk
      by_cases hji : j = i
      · subst j
        have hki : k ≠ i := fun hEq ↦ hSelf i (hEq ▸ hjk)
        have hkS := (Finset.mem_insert.mp hk).resolve_left hki
        rw [Function.update_self, Function.update_of_ne hki]
        exact fun hEq ↦ hb (Finset.mem_image.mpr
          ⟨k,Finset.mem_filter.mpr ⟨hkS,hjk⟩,hEq.symm⟩)
      · have hjS := (Finset.mem_insert.mp hj).resolve_left hji
        by_cases hki : k = i
        · subst k
          rw [Function.update_self, Function.update_of_ne hji]
          exact fun hEq ↦ hb (Finset.mem_image.mpr
            ⟨j,Finset.mem_filter.mpr ⟨hjS,hA hjk⟩,hEq⟩)
        · have hkS := (Finset.mem_insert.mp hk).resolve_left hki
          rw [Function.update_of_ne hji, Function.update_of_ne hki]
          exact hc j hjS k hkS hjk
  obtain ⟨c,hc⟩ := h Finset.univ
  exact ⟨c,fun i j ↦ hc i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

/-- In the same colour, distinct grid centres have distance larger than
`b / N`. The bound on the number of colours is independent of `N`. -/
theorem exists_unitScreeningGrid_colouring {N : ℕ} (hN : 0 < N) (b : ℕ) :
    ∃ c : (Fin 4 → Fin N) → Fin ((2 * b + 1) ^ 4),
      ∀ i j, i ≠ j → c i = c j →
        (b : ℝ) / (N : ℝ) < dist (unitScreeningGridCentre N i) (unitScreeningGridCentre N j) := by
  classical
  let A (i j : Fin 4 → Fin N) := i ≠ j ∧
    dist (unitScreeningGridCentre N i) (unitScreeningGridCentre N j) ≤ (b : ℝ) / (N : ℝ)
  letI : DecidableRel A := fun _ _ ↦ Classical.propDecidable _
  have hSym : Symmetric A := fun i j h ↦
    ⟨h.1.symm, (dist_comm (unitScreeningGridCentre N j) (unitScreeningGridCentre N i)).trans_le h.2⟩
  have hSelf : Irreflexive A := fun _ h ↦ h.1 rfl
  have hCount (i : Fin 4 → Fin N) : (Finset.univ.filter (A i)).card < (2 * b + 1) ^ 4 := by
    let D := Finset.univ.filter fun j ↦
      dist (unitScreeningGridCentre N j) (unitScreeningGridCentre N i) ≤ (b : ℝ) / (N : ℝ)
    have hSubset : Finset.univ.filter (A i) ⊆ D := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [dist_comm]
        exact (Finset.mem_filter.mp hj).2.2⟩
    have hi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [dist_self]
      positivity⟩
    have hStrict : Finset.univ.filter (A i) ⊂ D :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hSubset,fun h ↦ hSelf i (Finset.mem_filter.mp (h ▸ hi)).2⟩
    exact (Finset.card_lt_card hStrict).trans_le
      (unitScreeningGrid_near_count hN b (unitScreeningGridCentre N i))
  obtain ⟨c,hc⟩ := exists_colouring_of_card_neighbours A hSym hSelf (by positivity) hCount
  exact ⟨c,fun i j hNe hEq ↦ lt_of_not_ge fun hNear ↦ hc i j ⟨hNe,hNear⟩ hEq⟩

/-- Separation in one colour gives disjoint enlarged balls for all the
candidate and Gaussian regions whose radii sum to at most the grid threshold. -/
theorem disjoint_screeningGrid_balls_of_colour {N b K : ℕ}
    (c : (Fin 4 → Fin N) → Fin K)
    (hc : ∀ i j, i ≠ j → c i = c j →
      (b : ℝ) / (N : ℝ) < dist (unitScreeningGridCentre N i) (unitScreeningGridCentre N j))
    {i j : Fin 4 → Fin N} (hij : i ≠ j) (hColour : c i = c j)
    {R S : ℝ} (hRS : R + S ≤ (b : ℝ) / (N : ℝ)) :
    Disjoint (Metric.closedBall (unitScreeningGridCentre N i) R)
      (Metric.closedBall (unitScreeningGridCentre N j) S) := by
  refine disjoint_left.mpr fun x hx hy ↦ ?_
  have hTri := dist_triangle (unitScreeningGridCentre N i) x (unitScreeningGridCentre N j)
  rw [dist_comm (unitScreeningGridCentre N i) x] at hTri
  linarith [hc i j hij hColour, Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]

end FixedMass
