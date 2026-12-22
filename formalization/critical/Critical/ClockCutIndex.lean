import Critical.ClockManyFifthBound

/-! Reindex the product-slot daughters on the finitary four-point alphabet. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass
open scoped Classical
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)

private abbrev FourRest := {i : Fin 4 // i ∈ ({1,2,3} : Finset (Fin 4))}

private def fourIndex : Option FourRest ≃ Fin 4 where
  toFun j := j.elim 0 Subtype.val
  invFun := ![none,some ⟨1,by decide⟩,some ⟨2,by decide⟩,some ⟨3,by decide⟩]
  left_inv j := by
    rcases j with _ | ⟨i,hi⟩
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
  right_inv j := by fin_cases j <;> rfl

private def fiveIndex : Option (Option FourRest) ≃ Fin 5 where
  toFun j := j.elim 0 (fun k => k.elim 1 (fun i => i.1.castSucc+1))
  invFun := ![none,some none,some (some ⟨1,by decide⟩),some (some ⟨2,by decide⟩),some (some ⟨3,by decide⟩)]
  left_inv j := by
    rcases j with _ | (_ | ⟨i,hi⟩)
    · rfl
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
  right_inv j := by fin_cases j <;> rfl

theorem single_four (X : Fin 4 → Z → ℂ) (L : Z → ℂ) :
    oneRootOrderedCumulant μ X L {1,2,3} = uvOrderedCumulant μ ![L,X 1,X 2,X 3] := by
  have he : (fun j : Option FourRest => j.elim L (fun i => X i.1)) = ![L,X 1,X 2,X 3] ∘ fourIndex := by
    funext j
    rcases j with _ | ⟨i,hi⟩
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
  unfold oneRootOrderedCumulant
  rw [he,uvOrderedCumulant_reindex]

theorem double_five (X : Fin 4 → Z → ℂ) (L R : Z → ℂ) :
    twoRootOrderedCumulant μ X L R {1,2,3} = uvOrderedCumulant μ ![L,R,X 1,X 2,X 3] := by
  have he : (fun j : Option (Option FourRest) => j.elim L (fun k => k.elim R (fun i => X i.1))) =
      ![L,R,X 1,X 2,X 3] ∘ fiveIndex := by
    funext j
    rcases j with _ | (_ | ⟨i,hi⟩)
    · rfl
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
  unfold twoRootOrderedCumulant
  rw [he,uvOrderedCumulant_reindex]


private def pairIndex (i j : Fin 4) (h : i ≠ j) :
    Option {k : Fin 4 // k ∈ ({i,j} : Finset (Fin 4))} ≃ Fin 3 where
  toFun k := k.elim 0 (fun u => if u.1 = i then 1 else 2)
  invFun := ![none,some ⟨i,by simp⟩,some ⟨j,by simp⟩]
  left_inv k := by
    rcases k with _ | ⟨k,hk⟩
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp
      · simp [Ne.symm h]
  right_inv k := by fin_cases k <;> simp [Ne.symm h]

theorem single_pair_slots (X : Fin 4 → Z → ℂ) (L : Z → ℂ) (i j : Fin 4) (h : i ≠ j) :
    oneRootOrderedCumulant μ X L {i,j} = uvOrderedCumulant μ ![L,X i,X j] := by
  have he : (fun k : Option {k : Fin 4 // k ∈ ({i,j} : Finset (Fin 4))} =>
    k.elim L (fun u => X u.1)) = ![L,X i,X j] ∘ pairIndex i j h := by
    funext k
    rcases k with _ | ⟨k,hk⟩
    · rfl
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [pairIndex]
      · simp [pairIndex,Ne.symm h]
  unfold oneRootOrderedCumulant
  rw [he,uvOrderedCumulant_reindex]

end Critical.Shield.Alarm.Mass.Force

