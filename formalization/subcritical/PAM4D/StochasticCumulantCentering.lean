import PAM4D.TaggedRootedCovariance

/-! Constants in one slot disappear from every actual cumulant of order at least two. -/

open Filter Function Finset MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]

local instance centeringPartitionFintype (U : Type*) [Finite U] : Fintype (Setoid U) := diagramPartitionsFintype U
local instance centeringQuotientFintype {U : Type*} [Finite U] (p : Setoid U) : Fintype (Quotient p) := Fintype.ofFinite _

private theorem kerBlockMoments_eq {J : Type*} [Fintype J] (f : V → J) (hf : Surjective f)
    (X : V → Ω → ℂ) :
    (∏ b : Quotient (Setoid.ker f), ∫ ω, ∏ i : UVDependentBlock (Setoid.ker f) b, X i.1 ω ∂P) =
      ∏ j : J, ∫ ω, ∏ i : V, (if f i = j then X i ω else 1) ∂P := by
  let e := Setoid.quotientKerEquivOfSurjective f hf
  apply Fintype.prod_equiv e
  intro b
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  have hEq (i : V) : f i = e b ↔ Quotient.mk (Setoid.ker f) i = b := by
    change e (Quotient.mk (Setoid.ker f) i) = e b ↔ _
    exact e.injective.eq_iff
  simp_rw [hEq]
  rw [← Finset.prod_filter]
  exact (Finset.prod_subtype _ (fun i => by simp) (fun i : V => X i ω)).symm

private theorem adjoinBlockMoments_one [IsProbabilityMeasure P] (X : V → Ω → ℂ)
    (p : Setoid V) (b : Option (Quotient p)) :
    let Y : Option V → Ω → ℂ := fun i => i.elim (fun _ => 1) X
    let q := diagramAdjoinPartition p b
    (∏ j : Quotient q, ∫ ω, ∏ i : UVDependentBlock q j, Y i.1 ω ∂P) =
      ∏ j : Quotient p, ∫ ω, ∏ i : V, (if Quotient.mk p i = j then X i ω else 1) ∂P := by
  intro Y q
  cases b with
  | none =>
    let f := diagramAdjoinLabel p none
    have hf : Surjective f := by
      intro j
      cases j with
      | none => exact ⟨none,rfl⟩
      | some j =>
        obtain ⟨i,rfl⟩ := Quotient.exists_rep j
        exact ⟨some i,rfl⟩
    change (∏ j : Quotient (Setoid.ker f), ∫ ω, ∏ i : UVDependentBlock (Setoid.ker f) j, Y i.1 ω ∂P) = _
    rw [kerBlockMoments_eq f hf Y,Fintype.prod_option]
    simp [Fintype.prod_option,f,diagramAdjoinLabel,Y]
  | some b =>
    let f (i : Option V) := i.elim b (Quotient.mk p)
    have hf : Surjective f := by
      intro j
      obtain ⟨i,rfl⟩ := Quotient.exists_rep j
      exact ⟨some i,rfl⟩
    have hq : q = Setoid.ker f := by
      ext i j
      cases i <;> cases j <;> simp [q,diagramAdjoinPartition,diagramAdjoinLabel,Setoid.ker,Function.onFun,f]
    rw [hq,kerBlockMoments_eq f hf Y]
    apply Finset.prod_congr rfl
    intro j _
    simp [Fintype.prod_option,f,Y]

private theorem uvOrderedCumulant_option_one [Nonempty V] [IsProbabilityMeasure P] (X : V → Ω → ℂ) :
    uvOrderedCumulant P (fun i : Option V => i.elim (fun _ => 1) X) = 0 := by
  let Y : Option V → Ω → ℂ := fun i => i.elim (fun _ => 1) X
  let F (p : Setoid (Option V)) := (diagramPartitionWeight p : ℂ)*
    ∏ j : Quotient p, ∫ ω, ∏ i : UVDependentBlock p j, Y i.1 ω ∂P
  let E := diagramAdjoinPartition_equiv (V := V)
  change (∑ p, F p) = 0
  rw [← E.sum_comp F,Fintype.sum_sigma]
  apply Finset.sum_eq_zero
  intro p _
  let M := ∏ j : Quotient p, ∫ ω, ∏ i : V, (if Quotient.mk p i = j then X i ω else 1) ∂P
  have hF (b : Option (Quotient p)) : F (E ⟨p,b⟩) = (diagramPartitionWeight (diagramAdjoinPartition p b) : ℂ)*M := by
    change (diagramPartitionWeight (diagramAdjoinPartition p b):ℂ)*_ = _
    exact congrArg ((diagramPartitionWeight (diagramAdjoinPartition p b):ℂ)* ·) (adjoinBlockMoments_one (P := P) X p b)
  simp_rw [hF,← Finset.sum_mul,← Int.cast_sum,diagramAdjoinPartition_sum_zero,Int.cast_zero,zero_mul]

theorem uvOrderedCumulant_const_slot [IsProbabilityMeasure P] (hV : 2 ≤ Fintype.card V)
    (e : V) (X : V → Ω → ℂ) (c : ℂ) (hX : ∀ ω, X e ω = c) : uvOrderedCumulant P X = 0 := by
  let U := {j : V // j ≠ e}
  let eq : Option U ≃ V := Equiv.optionSubtypeNe e
  have hU : Nonempty U := by
    apply Fintype.card_pos_iff.mp
    have hCard := Fintype.card_congr eq
    rw [Fintype.card_option] at hCard
    omega
  letI : Nonempty U := hU
  let Y (i : U) := X i.1
  let Z (i : Option U) : Ω → ℂ := i.elim (fun _ => 1) Y
  let w (i : Option U) : ℂ := i.elim c (fun _ => 1)
  rw [← uvOrderedCumulant_reindex eq X]
  have hEq : X ∘ eq = fun i ω => w i*Z i ω := by
    funext i ω
    cases i with
    | none => simpa only [Function.comp_apply,eq,Equiv.optionSubtypeNe_none,w,Z,Option.elim_none,mul_one] using hX ω
    | some i =>
      change X (Equiv.optionSubtypeNe e (some i)) ω = 1*X i.1 ω
      rw [Equiv.optionSubtypeNe_some,one_mul]
  rw [hEq,uvOrderedCumulant_mul_slots,uvOrderedCumulant_option_one Y,mul_zero]

theorem uvOrderedCumulant_sub_const [IsProbabilityMeasure P] (hV : 2 ≤ Fintype.card V)
    (X : V → Ω → ℂ) (c : V → ℂ)
    (hI : ∀ a : V → Bool, ∀ (p : Setoid V) (b : Quotient p),
      Integrable (fun ω => ∏ i : UVDependentBlock p b, if a i.1 then X i.1 ω else -c i.1) P) :
    uvOrderedCumulant P (fun i ω => X i ω - c i) = uvOrderedCumulant P X := by
  let Z (i : V) (b : Bool) (ω : Ω) : ℂ := if b then X i ω else -c i
  have hSum (i : V) (ω : Ω) : X i ω-c i = ∑ b, Z i b ω := by
    simp [Z,Fintype.sum_bool,sub_eq_add_neg,add_comm]
  simp_rw [hSum]
  rw [uvOrderedCumulant_sum_choices Z hI,Finset.sum_eq_single (fun _ => true)]
  · simp [Z]
  · intro a _ ha
    have he : ∃ i, a i = false := by
      by_contra! h
      exact ha (funext fun i => Bool.ne_false_iff.mp (h i))
    obtain ⟨i,hi⟩ := he
    exact uvOrderedCumulant_const_slot hV i (fun j => Z j (a j)) (-c i) (fun ω => by simp [Z,hi])
  · simp

end PAM4D
