import PAM4D.MomentPartitionInversion
import PAM4D.TaggedRootedCovariance
import PAM4D.Gaussian
import Mathlib.Data.Setoid.Partition

/-!
# Exact moment inversion for the real tested stochastic field
-/

open Finset MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

local instance testedPartitionFintype (U : Type*) [Finite U] : Fintype (Setoid U) := diagramPartitionsFintype U
local instance testedQuotientFintype (U : Type*) [Finite U] (p : Setoid U) :
    Fintype (Quotient p) := Fintype.ofFinite _

private def testedPartitionBlocks (n : ℕ) (p : Setoid (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun b : Quotient p ↦ (Set.toFinite {x : Fin n | Quotient.mk p x = b}).toFinset)

private def testedPartitionBlock_equiv (n : ℕ) (p : Setoid (Fin n)) :
    Quotient p ≃ {b // b ∈ testedPartitionBlocks n p} :=
  Equiv.ofBijective
    (fun b ↦ ⟨_, Finset.mem_image_of_mem _ (mem_univ b)⟩) (by
      constructor
      · intro a b h
        have h₀ := congrArg Subtype.val h
        obtain ⟨x,rfl⟩ := Quotient.exists_rep a
        have hx : x ∈ (Set.toFinite {y : Fin n | Quotient.mk p y = Quotient.mk p x}).toFinset :=
          (Set.Finite.mem_toFinset _).mpr rfl
        change (Set.toFinite {y : Fin n | Quotient.mk p y = Quotient.mk p x}).toFinset =
          (Set.toFinite {y : Fin n | Quotient.mk p y = b}).toFinset at h₀
        rw [h₀] at hx
        exact (Set.Finite.mem_toFinset (a := x) _).mp hx
      · rintro ⟨b,hb⟩
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
        exact ⟨a,rfl⟩)

private theorem testedPartitionBlocks_mem_slotPartitions (n : ℕ) (p : Setoid (Fin n)) :
    testedPartitionBlocks n p ∈ slotPartitions n := by
  rw [slotPartitions, mem_filter]
  refine ⟨mem_univ _, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨b,_,rfl⟩ := mem_image.mp hB
    obtain ⟨x,rfl⟩ := Quotient.exists_rep b
    exact ⟨x, (Set.Finite.mem_toFinset _).mpr rfl⟩
  · intro B hB C hC hBC
    obtain ⟨b,_,rfl⟩ := mem_image.mp hB
    obtain ⟨c,_,rfl⟩ := mem_image.mp hC
    rw [Finset.disjoint_left]
    intro x hxb hxc
    have hxb' : Quotient.mk p x = b := (Set.Finite.mem_toFinset (a := x) _).mp hxb
    have hxc' : Quotient.mk p x = c := (Set.Finite.mem_toFinset (a := x) _).mp hxc
    have h : b = c := hxb'.symm.trans hxc'
    exact hBC (congrArg (fun d : Quotient p ↦ (Set.toFinite {y : Fin n | Quotient.mk p y = d}).toFinset) h)
  · intro x
    exact ⟨_, mem_image_of_mem _ (mem_univ (Quotient.mk p x)), (Set.Finite.mem_toFinset _).mpr rfl⟩

private theorem testedPartitionBlocks_injective (n : ℕ) : Function.Injective (testedPartitionBlocks n) := by
  intro p q hpq
  ext x y
  have h (p q : Setoid (Fin n)) (hpq : testedPartitionBlocks n p = testedPartitionBlocks n q)
      (hp : p x y) : q x y := by
    let b := Quotient.mk p x
    let B := (Set.toFinite {y : Fin n | Quotient.mk p y = b}).toFinset
    have hB : B ∈ testedPartitionBlocks n q := hpq ▸ mem_image_of_mem _ (mem_univ b)
    obtain ⟨c,_,hc⟩ := mem_image.mp hB
    have h₁ : x ∈ B := (Set.Finite.mem_toFinset _).mpr rfl
    have h₂ : y ∈ B := (Set.Finite.mem_toFinset _).mpr (Quotient.sound (p.symm' hp))
    rw [← hc] at h₁ h₂
    have h₁' : Quotient.mk q x = c := (Set.Finite.mem_toFinset (a := x) _).mp h₁
    have h₂' : Quotient.mk q y = c := (Set.Finite.mem_toFinset (a := y) _).mp h₂
    exact Quotient.exact (h₁'.trans h₂'.symm)
  exact ⟨h p q hpq, h q p hpq.symm⟩

private theorem testedPartitionBlocks_surjective (n : ℕ) (s : Finset (Finset (Fin n)))
    (hs : s ∈ slotPartitions n) : ∃ p, testedPartitionBlocks n p = s := by
  have hs' := (Finset.mem_filter.mp (show s ∈ Finset.univ.filter _ from hs)).2
  let c : Set (Set (Fin n)) := (fun b : Finset (Fin n) ↦ (b : Set (Fin n))) '' (s : Set _)
  have hc : Setoid.IsPartition c := by
    constructor
    · rintro ⟨b,hb,hb₀⟩
      obtain ⟨x,hx⟩ := hs'.1 b hb
      have hxb : x ∈ (b : Set (Fin n)) := hx
      change (b : Set (Fin n)) = ∅ at hb₀
      rw [hb₀] at hxb
      exact hxb
    · intro x
      obtain ⟨b,hb,hxb⟩ := hs'.2.2 x
      refine ⟨(b : Set (Fin n)), ⟨mem_image_of_mem _ hb,hxb⟩, ?_⟩
      rintro _ ⟨⟨d,hd,rfl⟩,hxd⟩
      by_cases h : d = b
      · rw [h]
      · exact False.elim ((Finset.disjoint_left.mp (hs'.2.1 d hd b hb h)) hxd hxb)
  let p := Setoid.mkClasses c hc.2
  have hp : p.classes = c := Setoid.classes_mkClasses c hc
  have hB (b : Finset (Fin n)) : b ∈ testedPartitionBlocks n p ↔ (b : Set (Fin n)) ∈ p.classes := by
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      rw [Set.Finite.coe_toFinset]
      exact ⟨x, Set.ext fun y ↦ Quotient.eq⟩
    · rintro ⟨x,hx⟩
      apply Finset.mem_image.mpr
      refine ⟨Quotient.mk p x, mem_univ _, ?_⟩
      apply Finset.coe_injective
      rw [Set.Finite.coe_toFinset, hx]
      exact Set.ext fun y ↦ Quotient.eq
  refine ⟨p, Finset.ext fun b ↦ (hB b).trans ?_⟩
  rw [hp]
  exact ⟨fun ⟨d,hd,h⟩ ↦ Finset.coe_injective h ▸ hd, fun hb ↦ mem_image_of_mem _ hb⟩

theorem testedPartition_prod_sum_reindex {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R) :
    (∑ p : Setoid (Fin n), ∏ b : Quotient p, c (Nat.card (momentPartitionBlock p b))) =
      ∑ blocks ∈ slotPartitions n, ∏ B ∈ blocks, c B.card := by
  have hImage : Finset.univ.image (testedPartitionBlocks n) = slotPartitions n := by
    apply Finset.ext
    intro B
    rw [Finset.mem_image]
    exact ⟨fun ⟨p,_,h⟩ ↦ h ▸ testedPartitionBlocks_mem_slotPartitions n p, fun h ↦
      let ⟨p,hp⟩ := testedPartitionBlocks_surjective n B h
      ⟨p,mem_univ _,hp⟩⟩
  rw [← hImage, Finset.sum_image (fun _ _ _ _ h ↦ testedPartitionBlocks_injective n h)]
  apply Finset.sum_congr rfl
  intro p _
  have hProd := Finset.prod_attach (testedPartitionBlocks n p) (fun b ↦ c b.card)
  rw [← hProd, Finset.attach_eq_univ]
  apply Fintype.prod_equiv (testedPartitionBlock_equiv n p)
  intro d
  apply congrArg c
  change Set.ncard {x : Fin n | Quotient.mk p x = d} = _
  exact Set.ncard_eq_toFinset_card _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Real diagonal cumulants of the literal scalar tests used by the
Gaussian moment criterion. -/
def realTestedCumulant (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) : ℝ :=
  ∑ p : Setoid (Fin n), (diagramPartitionWeight p : ℝ) *
    ∏ b : Quotient p, ∫ ω, X ω ^ Nat.card (momentPartitionBlock p b) ∂P

theorem realTestedCumulant_ofReal (X : Ω → ℝ) (n : ℕ) :
    (realTestedCumulant P X n : ℂ) =
      uvOrderedCumulant P (fun _ : Fin n ↦ fun ω ↦ (X ω : ℂ)) := by
  simp only [realTestedCumulant, uvOrderedCumulant, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_prod, ← integral_complex_ofReal, Complex.ofReal_pow,
    Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card, UVDependentBlock, momentPartitionBlock]

/-- The literal stochastic cumulants satisfy the moment identity
required by the Gaussian limit, with no moment identity as an input. -/
theorem realTestedCumulant_moment [IsProbabilityMeasure P] (X : Ω → ℝ) (n : ℕ) :
    (∫ ω, X ω ^ n ∂P) =
      ∑ blocks ∈ slotPartitions n, ∏ B ∈ blocks, realTestedCumulant P X B.card := by
  let m (j : ℕ) : ℂ := (∫ ω, X ω ^ j ∂P : ℝ)
  have hm : m 0 = 1 := by simp [m]
  have hC (j : ℕ) : diagonalPartitionCumulant m j = (realTestedCumulant P X j : ℂ) := by
    simp [diagonalPartitionCumulant, realTestedCumulant, m, Complex.ofReal_sum, Complex.ofReal_prod,
      Complex.ofReal_mul]
  have h := momentPartition_diagonal_inversion m hm n
  rw [testedPartition_prod_sum_reindex] at h
  simp_rw [hC] at h
  dsimp only [m] at h
  exact_mod_cast h

end PAM4D
