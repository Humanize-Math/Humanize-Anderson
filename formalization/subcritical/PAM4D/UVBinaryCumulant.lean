import PAM4D.UVDependentDiagramIntegration

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

noncomputable local instance uvBinaryPartitions : Fintype (Setoid (Fin 2)) :=
  diagramPartitionsFintype (Fin 2)

noncomputable local instance uvBinaryBlocks (p : Setoid (Fin 2)) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

private theorem uvBinaryPartition_cases (p : Setoid (Fin 2)) : p = ⊤ ∨ p = ⊥ := by
  by_cases h : p 0 1
  · left
    ext a b
    change p a b ↔ True
    rw [iff_true]
    fin_cases a <;> fin_cases b
    all_goals first | exact p.refl _ | exact h | exact p.symm h
  · right
    ext a b
    change p a b ↔ a = b
    fin_cases a <;> fin_cases b
    · exact ⟨fun _ => rfl, fun _ => p.refl _⟩
    · exact ⟨fun hp => (h hp).elim, fun he => ((by decide : (0 : Fin 2) ≠ 1) he).elim⟩
    · exact ⟨fun hp => (h (p.symm hp)).elim, fun he => ((by decide : (1 : Fin 2) ≠ 0) he).elim⟩
    · exact ⟨fun _ => rfl, fun _ => p.refl _⟩

/-- In arity two the actual partition cumulant is the centered
    mixed moment, without a conjugation convention on the second argument. -/
theorem uvOrderedCumulant_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin 2 → Ω → ℂ) :
    uvOrderedCumulant P X =
      (∫ ω, X 0 ω * X 1 ω ∂P) - (∫ ω, X 0 ω ∂P) * (∫ ω, X 1 ω ∂P) := by
  let t : Setoid (Fin 2) := ⊤
  let b : Setoid (Fin 2) := ⊥
  have hNe : t ≠ b := by
    intro h
    have h' : t 0 1 = b 0 1 := congrArg (fun p : Setoid (Fin 2) => p 0 1) h
    change True = ((0 : Fin 2) = 1) at h'
    exact (by decide : (0 : Fin 2) ≠ 1) (h' ▸ True.intro)
  have hUniv : (univ : Finset (Setoid (Fin 2))) = {t,b} := by
    ext p
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact uvBinaryPartition_cases p
  letI : Unique (Quotient t) := ⟨⟨Quotient.mk t 0⟩, fun q =>
    Quotient.inductionOn' q fun _ => Quotient.sound (show True from True.intro)⟩
  let eTop : UVDependentBlock t (default : Quotient t) ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v,Subsingleton.elim _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTop :
      ((diagramPartitionWeight t : ℤ) : ℂ) *
        (∏ q : Quotient t, ∫ ω, ∏ v : UVDependentBlock t q, X v.1 ω ∂P) =
        ∫ ω, X 0 ω * X 1 ω ∂P := by
    have hW : diagramPartitionWeight t = 1 := by
      rw [diagramPartitionWeight, Nat.card_unique]
      norm_num [uvPartitionWeight]
    rw [hW, Int.cast_one, one_mul, Fintype.prod_unique]
    apply integral_congr_ae
    exact .of_forall fun ω => (eTop.prod_comp (fun v => X v ω)).trans (Fin.prod_univ_two _)
  let eBot : Fin 2 ≃ Quotient b :=
    Equiv.ofBijective (Quotient.mk b) ⟨fun _ _ h => Quotient.exact h, fun q =>
      Quotient.inductionOn' q fun v => ⟨v,rfl⟩⟩
  have hBot :
      ((diagramPartitionWeight b : ℤ) : ℂ) *
        (∏ q : Quotient b, ∫ ω, ∏ v : UVDependentBlock b q, X v.1 ω ∂P) =
        -((∫ ω, X 0 ω ∂P) * (∫ ω, X 1 ω ∂P)) := by
    have hCard : Nat.card (Quotient b) = 2 := by
      rw [Nat.card_congr eBot.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hW : diagramPartitionWeight b = -1 := by
      rw [diagramPartitionWeight, hCard]
      norm_num [uvPartitionWeight]
    rw [hW, Int.cast_neg, Int.cast_one, neg_one_mul]
    congr 1
    refine (eBot.prod_comp (fun q : Quotient b => ∫ ω, ∏ v : UVDependentBlock b q, X v.1 ω ∂P)).symm.trans ?_
    calc
      _ = ∏ v : Fin 2, ∫ ω, X v ω ∂P := by
        apply prod_congr rfl
        intro v hv
        apply integral_congr_ae
        exact .of_forall fun ω => by
          letI : Unique (UVDependentBlock b (eBot v)) :=
            ⟨⟨⟨v,rfl⟩⟩,fun a => Subtype.ext (Quotient.exact a.2)⟩
          change (∏ a : UVDependentBlock b (eBot v), X a.1 ω) = X v ω
          exact Fintype.prod_unique (fun a : UVDependentBlock b (eBot v) => X a.1 ω)
      _ = _ := Fin.prod_univ_two _
  unfold uvOrderedCumulant
  rw [hUniv, sum_insert (by simpa only [mem_singleton] using hNe), sum_singleton, hTop, hBot, sub_eq_add_neg]

end PAM4D
