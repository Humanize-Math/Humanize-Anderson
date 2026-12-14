import PAM4D.CumulantPath
import PAM4D.RootedCumulantSplitting
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exact differential hierarchy with integrable connectors
-/

open Function MeasureTheory
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V R : Type*} [Fintype V] [NormedCommRing R] [NormedAlgebra ℝ R]

noncomputable local instance hierarchyPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance hierarchyBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

private abbrev HierarchySlot (p : Setoid V) (b : Quotient p) := {v : V // Quotient.mk p v = b}

private def partitionSlotRest {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (Z : V → S) (i : V) (p : Setoid V) : 𝕜 :=
  ∏ d ∈ Finset.univ.erase (Quotient.mk p i), E (∏ v : HierarchySlot p d, Z v.1)

private def partitionSlotBefore {S : Type*} [CommRing S] (Z : V → S) (i : V) (p : Setoid V) : S :=
  let j : HierarchySlot p (Quotient.mk p i) := ⟨i, rfl⟩
  ∏ v ∈ Finset.univ.erase j, Z v.1

private def partitionSlotMap (E : R →L[ℝ] ℝ) (Z : V → R) (i : V) (p : Setoid V) : R →L[ℝ] ℝ :=
  partitionSlotRest E.toLinearMap Z i p • (E.comp (ContinuousLinearMap.mul ℝ R (partitionSlotBefore Z i p)))

private theorem partition_slot_factor {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (Z : V → S) (i : V) (p : Setoid V) (x : S) :
    partitionSlotRest E Z i p * E (partitionSlotBefore Z i p * x) =
      ∏ b : Quotient p, E (∏ v : HierarchySlot p b, update Z i x v.1) := by
  let b := Quotient.mk p i
  let j : HierarchySlot p b := ⟨i, rfl⟩
  let M (d : Quotient p) (W : V → S) := E (∏ v : HierarchySlot p d, W v.1)
  have hOther (d : Quotient p) (hd : d ∈ Finset.univ.erase b) : M d Z = M d (update Z i x) := by
    apply congrArg E
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hne : v.1 ≠ i := by
      intro he
      exact (Finset.ne_of_mem_erase hd) (v.2.symm.trans (congrArg (Quotient.mk p) he))
    exact (update_of_ne hne x Z).symm
  have hRoot : E ((∏ v ∈ Finset.univ.erase j, Z v.1) * x) = M b (update Z i x) := by
    apply congrArg E
    rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    rw [update_self]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    exact (update_of_ne (fun he ↦ Finset.ne_of_mem_erase hv (Subtype.ext he)) x Z).symm
  change (∏ d ∈ Finset.univ.erase b, M d Z) * E ((∏ v ∈ Finset.univ.erase j, Z v.1) * x) =
    ∏ d : Quotient p, M d (update Z i x)
  rw [hRoot, Finset.prod_congr rfl hOther, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun d ↦ M d (update Z i x)) (Finset.mem_univ b)

private theorem partitionSlotMap_apply (E : R →L[ℝ] ℝ) (Z : V → R) (i : V) (p : Setoid V) (x : R) :
    partitionSlotMap E Z i p x = ∏ b : Quotient p, E (∏ v : HierarchySlot p b, update Z i x v.1) :=
  partition_slot_factor E.toLinearMap Z i p x

/-- Without a norm on the polynomial ring, a finite cumulant is linear
in any one slot when the other slots are fixed. -/
def finiteCumulantLinearSlot {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (Z : V → S) (i : V) : S →ₗ[𝕜] 𝕜 :=
  ∑ p : Setoid V, (diagramPartitionWeight p : 𝕜) •
    (partitionSlotRest E Z i p • E.comp (LinearMap.mulLeft 𝕜 (partitionSlotBefore Z i p)))

theorem finiteCumulantLinearSlot_apply {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (Z : V → S) (i : V) (x : S) :
    finiteCumulantLinearSlot E Z i x = finiteMomentCumulant E (update Z i x) := by
  simp only [finiteCumulantLinearSlot, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, partition_slot_factor, finiteMomentCumulant]

/-- In a fixed slot a cumulant is a finite sum of expectations against
fixed multipliers, with scalar weights determined by the other slots. -/
theorem finiteCumulantLinearSlot_finite_expectations {S 𝕜 : Type*}
    [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S] (E : S →ₗ[𝕜] 𝕜) (Z : V → S) (i : V) :
    ∃ (a : Setoid V → 𝕜) (q : Setoid V → S),
      ∀ x : S, finiteCumulantLinearSlot E Z i x = ∑ p : Setoid V, a p * E (q p * x) := by
  refine ⟨fun p ↦ (diagramPartitionWeight p : 𝕜) * partitionSlotRest E Z i p,
    fun p ↦ partitionSlotBefore Z i p, fun x ↦ ?_⟩
  simp only [finiteCumulantLinearSlot, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc]

/-- The finite moment cumulant is continuous linear in any fixed slot. -/
def finiteCumulantSlot (E : R →L[ℝ] ℝ) (Z : V → R) (i : V) : R →L[ℝ] ℝ :=
  ∑ p : Setoid V, (diagramPartitionWeight p : ℝ) • partitionSlotMap E Z i p

theorem finiteCumulantSlot_apply (E : R →L[ℝ] ℝ) (Z : V → R) (i : V) (x : R) :
    finiteCumulantSlot E Z i x = finiteMomentCumulant E.toLinearMap (update Z i x) := by
  simp only [finiteCumulantSlot, finiteMomentCumulant, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, partitionSlotMap_apply, ContinuousLinearMap.coe_coe]

/-- The slots other than the differentiated one. -/
def hierarchyRemaining (i : V) : Finset V := Finset.univ.erase i

private def hierarchySlotEquiv (i : V) : Option {j : V // j ∈ hierarchyRemaining i} ≃ V :=
  (Equiv.optionCongr (Equiv.subtypeEquivProp (funext fun j ↦ propext (by simp [hierarchyRemaining])))).trans
    (Equiv.optionSubtypeNe i)

theorem finiteCumulant_updated_eq_oneRoot {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (Z : V → S) (i : V) (x : S) :
    finiteMomentCumulant E (update Z i x) = oneRootCumulant E x Z (hierarchyRemaining i) := by
  rw [← finiteMomentCumulant_reindex E (hierarchySlotEquiv i)]
  unfold oneRootCumulant
  congr 1
  funext j
  cases j with
  | none => simp [hierarchySlotEquiv]
  | some j =>
      have h := Finset.ne_of_mem_erase j.2
      change update Z i x j.1 = Z j.1
      exact update_of_ne h x Z

/-- All partitions obtained by splitting one slot of the product cumulant
of a finite hierarchy. The first term contains both daughters in one block. -/
def cumulantConnectorSource {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (Z : V → S) (i : V) (x y : S) : 𝕜 :=
  twoRootCumulant E x y Z (hierarchyRemaining i) +
    ∑ A ∈ (hierarchyRemaining i).powerset,
      oneRootCumulant E x Z A * oneRootCumulant E y Z (hierarchyRemaining i \ A)

theorem finiteCumulant_updated_mul {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (hE : E 1 = 1) (Z : V → S) (i : V) (x y : S) :
    finiteMomentCumulant E (update Z i (x * y)) = cumulantConnectorSource E Z i x y :=
  (finiteCumulant_updated_eq_oneRoot E Z i _).trans
    (finiteMomentCumulant_product_split E hE x y Z (hierarchyRemaining i))

theorem finiteCumulantSlot_mul (E : R →L[ℝ] ℝ) (hE : E 1 = 1) (Z : V → R) (i : V) (x y : R) :
    finiteCumulantSlot E Z i (x * y) = cumulantConnectorSource E.toLinearMap Z i x y :=
  (finiteCumulantSlot_apply E Z i _).trans (finiteCumulant_updated_mul E.toLinearMap hE Z i x y)

omit [Fintype V] in
theorem oneRootCumulant_empty {S 𝕜 : Type*} [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (hE : E 1 = 1) (Z : V → S) (x : S) :
    oneRootCumulant E x Z ∅ = E x := by
  have h := congrFun (finiteMomentCumulant_oneRoot_block_expansion E hE x Z) ∅
  simpa [subsetConvolution, hE] using h.symm

omit [Fintype V] in
/-- The interior binary splits are exactly those with at least one
ordinary slot attached to each daughter. -/
theorem mem_cumulantProperSplit {S A : Finset V} :
    A ∈ (S.powerset.erase ∅).erase S ↔ A ⊆ S ∧ A.Nonempty ∧ (S \ A).Nonempty := by
  simp only [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨hne, hnA, hAS⟩ ↦
      ⟨hAS, hnA, fun hSA ↦ hne (Finset.Subset.antisymm hAS (Finset.sdiff_eq_empty_iff_subset.mp hSA))⟩,
    fun ⟨hAS, hnA, hnS⟩ ↦ ⟨fun he ↦ hnS (he ▸ Finset.sdiff_self A), hnA, hAS⟩⟩

/-- In arity at least two the whole-block term, the two distinct
singleton contributions and all proper binary splits exhaust the source. -/
theorem cumulantConnectorSource_singleton_split {S 𝕜 : Type*}
    [Nontrivial V] [CommRing S] [CommRing 𝕜] [Algebra 𝕜 S]
    (E : S →ₗ[𝕜] 𝕜) (hE : E 1 = 1) (Z : V → S) (i : V) (x y : S) :
    cumulantConnectorSource E Z i x y =
      twoRootCumulant E x y Z (hierarchyRemaining i) +
      E x * oneRootCumulant E y Z (hierarchyRemaining i) +
      oneRootCumulant E x Z (hierarchyRemaining i) * E y +
      ∑ A ∈ ((hierarchyRemaining i).powerset.erase ∅).erase (hierarchyRemaining i),
        oneRootCumulant E x Z A * oneRootCumulant E y Z (hierarchyRemaining i \ A) := by
  let S := hierarchyRemaining i
  let f (A : Finset V) := oneRootCumulant E x Z A * oneRootCumulant E y Z (S \ A)
  have hS : S ≠ ∅ := by
    obtain ⟨j, hj⟩ := exists_ne i
    have hmem : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
    exact Finset.nonempty_iff_ne_empty.mp ⟨j, hmem⟩
  have hSplit₁ := Finset.sum_erase_add S.powerset f (Finset.empty_mem_powerset S)
  have hSplit₂ := Finset.sum_erase_add (S.powerset.erase ∅) f
    (Finset.mem_erase.mpr ⟨hS, Finset.mem_powerset_self S⟩)
  calc
    _ = twoRootCumulant E x y Z S + ((∑ A ∈ (S.powerset.erase ∅).erase S, f A) + f S + f ∅) :=
      congrArg (twoRootCumulant E x y Z S + ·) ((congrArg (· + f ∅) hSplit₂).trans hSplit₁).symm
    _ = _ := by
      simp only [f, Finset.sdiff_self, Finset.sdiff_empty, oneRootCumulant_empty E hE]
      ac_rfl

/-- Exact hierarchy for a differentiable family with an integrable
product connector in each slot. The measure can be the product measure of
the two connector coordinates. Any scalar connector weight can be included
in either daughter. -/
theorem finiteMomentCumulant_connector_hasDerivAt [CompleteSpace R] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (E : R →L[ℝ] ℝ) (hE : E 1 = 1)
    {X : V → ℝ → R} {t : ℝ} (left right : V → Ω → R)
    (hI : ∀ i, Integrable (fun ω ↦ left i ω * right i ω) μ)
    (hX : ∀ i, HasDerivAt (X i) (∫ ω, left i ω * right i ω ∂μ) t) :
    HasDerivAt (fun s ↦ finiteMomentCumulant E.toLinearMap (fun i ↦ X i s))
      (∑ i, ∫ ω, cumulantConnectorSource E.toLinearMap (fun j ↦ X j t) i (left i ω) (right i ω) ∂μ) t := by
  have hD := finiteMomentCumulant_hasDerivAt E hX
  convert hD using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L := finiteCumulantSlot E (fun j ↦ X j t) i
  rw [← finiteCumulantSlot_apply]
  calc
    _ = ∫ ω, L (left i ω * right i ω) ∂μ := by simp only [L, finiteCumulantSlot_mul E hE]
    _ = _ := L.integral_comp_comm (hI i)

end PAM4D
