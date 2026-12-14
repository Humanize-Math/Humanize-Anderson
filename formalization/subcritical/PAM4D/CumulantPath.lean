import PAM4D.CumulantExpansion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiation of a finite cumulant

Differentiating the finite moment–cumulant expression replaces one slot
at a time by its tangent. The regrouping uses each slot's unique block.
-/

open Function MeasureTheory
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V R : Type*} [Fintype V] [NormedCommRing R] [NormedAlgebra ℝ R]

noncomputable local instance cumulantPathPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance cumulantPathBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

private abbrev CumulantPathSlot (p : Setoid V) (b : Quotient p) := {v : V // Quotient.mk p v = b}

private def cumulantPathSlots (p : Setoid V) : (Σ b : Quotient p, CumulantPathSlot p b) ≃ V where
  toFun i := i.2.1
  invFun v := ⟨Quotient.mk p v, ⟨v, rfl⟩⟩
  left_inv := by
    rintro ⟨b, v, rfl⟩
    rfl
  right_inv _ := rfl

private theorem product_update_one {X S : Type*} [Fintype X] [DecidableEq X] [CommMonoid S]
    (f : X → S) (i : X) (x : S) :
    (∏ j, Function.update f i x j) = (∏ j ∈ Finset.univ.erase i, f j) * x := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.erase_eq,
    mul_comm]

/-- The derivative of the finite expectation formula is the sum of
cumulants with the tangent inserted in the corresponding slot. -/
theorem finiteMomentCumulant_hasDerivAt (E : R →L[ℝ] ℝ)
    {X : V → ℝ → R} {Y : V → R} {t : ℝ} (hd : ∀ i, HasDerivAt (X i) (Y i) t) :
    HasDerivAt (fun s ↦ finiteMomentCumulant E.toLinearMap (fun i ↦ X i s))
      (∑ i, finiteMomentCumulant E.toLinearMap (Function.update (fun j ↦ X j t) i (Y i))) t := by
  let U (i : V) := Function.update (fun j ↦ X j t) i (Y i)
  let M (p : Setoid V) (b : Quotient p) (e : V → R) :=
    E (∏ j : CumulantPathSlot p b, e j.1)
  let P (p : Setoid V) (e : V → R) := ∏ b : Quotient p, M p b e
  let A (p : Setoid V) (b : Quotient p) (i : CumulantPathSlot p b) :=
    (∏ j ∈ Finset.univ.erase i, X j.1 t) * Y i.1
  have hM (p : Setoid V) (b : Quotient p) :
      HasDerivAt (fun s ↦ M p b (fun j ↦ X j s))
        (∑ i : CumulantPathSlot p b, E (A p b i)) t := by
    have hProd : HasDerivAt (fun s ↦ ∏ j : CumulantPathSlot p b, X j.1 s)
        (∑ i : CumulantPathSlot p b, A p b i) t :=
      HasDerivAt.finset_prod (fun j _ ↦ hd j.1)
    simpa only [M, map_sum] using E.hasFDerivAt.comp_hasDerivAt t hProd
  have hProd (p : Setoid V) :
      HasDerivAt (fun s ↦ P p (fun j ↦ X j s))
        (∑ b : Quotient p, (∏ c ∈ Finset.univ.erase b, M p c (fun j ↦ X j t)) *
          (∑ i : CumulantPathSlot p b, E (A p b i))) t :=
    HasDerivAt.finset_prod (fun b _ ↦ hM p b)
  have hSlot (p : Setoid V) (b : Quotient p) (i : CumulantPathSlot p b) :
      P p (U i.1) = (∏ c ∈ Finset.univ.erase b, M p c (fun j ↦ X j t)) * E (A p b i) := by
    have hIn : M p b (U i.1) = E (A p b i) := by
      change E (∏ j : CumulantPathSlot p b, U i.1 j.1) = _
      have hfun (j : CumulantPathSlot p b) :
          U i.1 j.1 = Function.update (fun z : CumulantPathSlot p b ↦ X z.1 t) i (Y i.1) j := by
        by_cases h : j = i
        · subst j
          simp [U]
        · have hv : j.1 ≠ i.1 := fun e ↦ h (Subtype.ext e)
          simp [U, h, hv]
      simp_rw [hfun]
      rw [product_update_one]
    have hOther (c : Quotient p) (hc : c ≠ b) : M p c (U i.1) = M p c (fun j ↦ X j t) := by
      apply congrArg E
      apply Finset.prod_congr rfl
      intro j _
      have hv : j.1 ≠ i.1 := by
        intro he
        exact hc (j.2.symm.trans ((congrArg (Quotient.mk p) he).trans i.2))
      simp [U, hv]
    have hUpdate : (fun c ↦ M p c (U i.1)) =
        Function.update (fun c ↦ M p c (fun j ↦ X j t)) b (E (A p b i)) := by
      funext c
      by_cases hc : c = b
      · subst c
        simpa only [Function.update_self] using hIn
      · simpa only [Function.update_of_ne hc] using hOther c hc
    simp only [P, hUpdate, product_update_one]
  have hP (p : Setoid V) : HasDerivAt (fun s ↦ P p (fun j ↦ X j s))
      (∑ i, P p (U i)) t := by
    convert hProd p using 1
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_sigma']
    exact ((cumulantPathSlots p).sum_comp (fun i ↦ P p (U i))).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ hSlot p i.1 i.2)
  have hsum : HasDerivAt (fun s ↦ ∑ p : Setoid V,
      (diagramPartitionWeight p : ℝ) * P p (fun j ↦ X j s))
      (∑ p : Setoid V, (diagramPartitionWeight p : ℝ) * ∑ i, P p (U i)) t :=
    HasDerivAt.sum (fun p _ ↦ (hP p).const_mul _)
  unfold finiteMomentCumulant
  convert hsum using 1
  simp_rw [P, M, U, Finset.mul_sum]
  exact Finset.sum_comm

end PAM4D
