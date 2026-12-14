import PAM4D.TaggedProjectedShort
import PAM4D.StochasticBareMassPath

/-!
# Identifying root-indexed Wilson terms with their actual low cumulants
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {U V : Type*} [Fintype U] [Fintype V]

local instance taggedRootPartitionFintype (X : Type*) [Fintype X] : Fintype (Setoid X) :=
  diagramPartitionsFintype X

local instance taggedRootBlockFintype {X : Type*} [Fintype X] (p : Setoid X) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Relabeling every argument slot preserves the actual Bochner moments
of every block, and therefore the stochastic cumulant. -/
theorem uvOrderedCumulant_reindex (e : V ≃ U) (X : U → Ω → ℂ) :
    uvOrderedCumulant P (X ∘ e) = uvOrderedCumulant P X := by
  unfold uvOrderedCumulant
  apply Fintype.sum_equiv (diagramPartitionEquiv e)
  intro p
  rw [show diagramPartitionWeight (diagramPartitionEquiv e p) = diagramPartitionWeight p from
    congrArg (fun n : ℕ => uvPartitionWeight (n-1)) (diagramPartitionEquiv_card e p)]
  congr 1
  let q := diagramPartitionEquiv e p
  have hr (x y : V) : p x y ↔ q (e x) (e y) := by
    simp [q, diagramPartitionEquiv, Setoid.comap_rel]
  let eq := Quotient.congr e hr
  apply Fintype.prod_equiv eq
  intro b
  let ef (x : UVDependentBlock p b) : UVDependentBlock q (eq b) :=
    ⟨e x.1, congrArg eq x.2⟩
  have hbij : Function.Bijective ef := by
    refine ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y,hy⟩
    have hb : Quotient.mk p (e.symm y) = b := by
      apply eq.injective
      change Quotient.mk q (e (e.symm y)) = eq b
      rw [e.apply_symm_apply]
      exact hy
    exact ⟨⟨e.symm y,hb⟩, Subtype.ext (e.apply_symm_apply y)⟩
  apply integral_congr_ae
  exact .of_forall fun ω => (Equiv.ofBijective ef hbij).prod_comp (fun y => X y.1 ω)

omit [Fintype V] in
/-- The empty block in the Wilson source is the expectation of the
attached daughter at its actual two endpoint positions. -/
theorem wilsonOneRootDensity_empty_eq_mean (X : V → Ω → ℂ) (l : Ω → ℂ) :
    wilsonOneRootDensity (P := P) X l ∅ = ∫ ω, l ω ∂P := by
  unfold wilsonOneRootDensity
  let e : Fin 1 ≃ Option {j : V // j ∈ (∅ : Finset V)} := Equiv.ofBijective (fun _ => none) ⟨
    fun _ _ _ => Subsingleton.elim _ _, fun u => by
      cases u with
      | none => exact ⟨0,rfl⟩
      | some v => exact (Finset.not_mem_empty v.1 v.2).elim⟩
  rw [← uvOrderedCumulant_reindex e, uvOrderedCumulant_fin_one]
  rfl

private def taggedOneSlotEquiv (j : V) : Fin 1 ≃ {k : V // k ∈ ({j} : Finset V)} :=
  Equiv.ofBijective (fun _ => ⟨j,Finset.mem_singleton_self j⟩) ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun k => ⟨0, Subtype.ext (Finset.mem_singleton.mp k.2).symm⟩⟩

omit [Fintype V] in
/-- The right or left single-root singleton block is the actual
covariance, in the order daughter first and surviving slot second. -/
theorem wilsonOneRootDensity_singleton_eq_covariance (X : V → Ω → ℂ) (l : Ω → ℂ) (j : V) :
    wilsonOneRootDensity (P := P) X l ({j} : Finset V) = uvOrderedCumulant P ![l,X j] := by
  let e := (finSuccEquiv 1).trans (Equiv.optionCongr (taggedOneSlotEquiv j))
  unfold wilsonOneRootDensity
  rw [← uvOrderedCumulant_reindex e]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [Fintype V] in
/-- The upward term in a covariance derivative is the true three-slot
cumulant, with order left daughter, right daughter, surviving slot. -/
theorem wilsonTwoRootDensity_singleton_eq_third (X : V → Ω → ℂ) (l r : Ω → ℂ) (j : V) :
    wilsonTwoRootDensity (P := P) X l r ({j} : Finset V) = uvOrderedCumulant P ![l,r,X j] := by
  let e₁ := (finSuccEquiv 1).trans (Equiv.optionCongr (taggedOneSlotEquiv j))
  let e := (finSuccEquiv 2).trans (Equiv.optionCongr e₁)
  unfold wilsonTwoRootDensity
  rw [← uvOrderedCumulant_reindex e]
  congr 1
  funext i
  fin_cases i <;> rfl

end PAM4D
