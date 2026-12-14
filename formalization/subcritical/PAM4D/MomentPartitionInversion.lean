import PAM4D.WickComponents

/-!
# Moment-cumulant inversion on labelled set partitions
-/

open Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {V : Type*} [Finite V]

local instance momentPartitionFintype (U : Type*) [Finite U] : Fintype (Setoid U) := diagramPartitionsFintype U
local instance momentPartitionQuotientFintype (U : Type*) [Finite U] (p : Setoid U) :
    Fintype (Quotient p) := Fintype.ofFinite _

theorem quotient_card_one_iff_top [Nonempty V] (p : Setoid V) :
    Nat.card (Quotient p) = 1 ↔ p = ⊤ := by
  constructor
  · intro h
    exact Quotient.subsingleton_iff.mp (Finite.card_le_one_iff_subsingleton.mp h.le)
  · rintro rfl
    haveI : Subsingleton (Quotient (⊤ : Setoid V)) := Quotient.subsingleton_iff.mpr rfl
    haveI : Nonempty (Quotient (⊤ : Setoid V)) := ⟨Quotient.mk ⊤ (Classical.choice ‹Nonempty V›)⟩
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩

/-- Möbius cancellation for the coarsenings of a single labelled
partition. This uses the already proved partition weight sum. -/
theorem diagramPartitionWeight_coarsening_sum [Nonempty V] (p : Setoid V) :
    (∑ q : {q : Setoid V // p ≤ q}, diagramPartitionWeight q.1) = if p = ⊤ then 1 else 0 := by
  classical
  haveI : Nonempty (Quotient p) := ⟨Quotient.mk p (Classical.choice ‹Nonempty V›)⟩
  let e := (Setoid.correspondence p).toEquiv
  have h (q : {q : Setoid V // p ≤ q}) : diagramPartitionWeight q.1 = diagramPartitionWeight (e q) := by
    unfold diagramPartitionWeight
    exact congrArg (fun n ↦ uvPartitionWeight (n - 1)) (Nat.card_congr (diagramCoarsening_blockEquiv p q)).symm
  calc
    _ = diagramPartitionMobiusSum (Quotient p) := by
      unfold diagramPartitionMobiusSum
      exact Fintype.sum_equiv e _ _ h
    _ = _ := by
      simp only [diagramPartitionMobiusSum_eq, quotient_card_one_iff_top]

open scoped Classical in
/-- Recover the top-partition contribution from the cumulative moments
by reversing the finite double sum. -/
theorem diagramPartition_inversion_at_top [Nonempty V] {R : Type*} [Ring R]
    (a : Setoid V → R) :
    (∑ q : Setoid V, (diagramPartitionWeight q : R) * ∑ p ∈ (univ.filter (· ≤ q)), a p) =
      a ⊤ := by
  classical
  simp only [mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm]
  have h (p : Setoid V) : (∑ q : Setoid V, if p ≤ q then (diagramPartitionWeight q : R) * a p else 0) =
      if p = ⊤ then a p else 0 := by
    have h₀ : (∑ q : Setoid V, if p ≤ q then (diagramPartitionWeight q : R) else 0) =
        if p = ⊤ then 1 else 0 := by
      rw [← sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      let cast := Int.castRingHom R
      have h := congrArg cast (diagramPartitionWeight_coarsening_sum p)
      rw [map_sum] at h
      change (∑ q : {q : Setoid V // p ≤ q}, (diagramPartitionWeight q.1 : R)) =
        cast (if p = ⊤ then 1 else 0) at h
      by_cases hp : p = ⊤ <;> simpa only [hp, if_true, if_false, map_one, map_zero] using h
    have h₁ (q : Setoid V) : (if p ≤ q then (diagramPartitionWeight q : R) * a p else 0) =
        (if p ≤ q then (diagramPartitionWeight q : R) else 0) * a p := by
      split_ifs <;> simp
    simp_rw [h₁, ← sum_mul, h₀]
    split_ifs <;> simp
  rw [show (∑ p : Setoid V,
      ∑ q : Setoid V, if p ≤ q then (diagramPartitionWeight q : R) * a p else 0) =
      ∑ p : Setoid V, if p = ⊤ then a p else 0 from sum_congr rfl fun p _ ↦ h p]
  simp

/-- The labels in a single block of a setoid. -/
abbrev momentPartitionBlock (p : Setoid V) (b : Quotient p) :=
  {v : V // Quotient.mk p v = b}

private def momentPartitionFamilyMap (p : Setoid V) (s : ∀ b : Quotient p, Setoid (momentPartitionBlock p b))
    (x : V) : Σ b : Quotient p, Quotient (s b) :=
  ⟨Quotient.mk p x, Quotient.mk _ ⟨x, rfl⟩⟩

omit [Finite V] in
private theorem momentPartitionFamilyMap_val (p : Setoid V)
    (s : ∀ b : Quotient p, Setoid (momentPartitionBlock p b))
    (b : Quotient p) (x : momentPartitionBlock p b) :
    momentPartitionFamilyMap p s x.1 = ⟨b, Quotient.mk (s b) x⟩ := by
  obtain ⟨x,h⟩ := x
  cases h
  rfl

/-- Refinements of (p) correspond to independent partitions of its
blocks. The inverse takes the kernel of the map listing both labels. -/
def momentPartitionRefinementEquiv (p : Setoid V) :
    {q : Setoid V // q ≤ p} ≃ (∀ b : Quotient p, Setoid (momentPartitionBlock p b)) where
  toFun q b := Setoid.comap Subtype.val q.1
  invFun s := ⟨Setoid.ker (momentPartitionFamilyMap p s), fun a b h ↦
    Quotient.exact (congrArg Sigma.fst h)⟩
  left_inv q := by
    apply Subtype.ext
    ext a b
    constructor
    · intro h
      have h₀ : Quotient.mk p a = Quotient.mk p b := congrArg Sigma.fst h
      have ha := momentPartitionFamilyMap_val p (fun v ↦ Setoid.comap Subtype.val q.1)
        (Quotient.mk p a) (⟨a,rfl⟩ : momentPartitionBlock p (Quotient.mk p a))
      have hb := momentPartitionFamilyMap_val p (fun v ↦ Setoid.comap Subtype.val q.1)
        (Quotient.mk p a) (⟨b,h₀.symm⟩ : momentPartitionBlock p (Quotient.mk p a))
      change momentPartitionFamilyMap p (fun v ↦ Setoid.comap Subtype.val q.1) a =
        momentPartitionFamilyMap p (fun v ↦ Setoid.comap Subtype.val q.1) b at h
      rw [ha,hb] at h
      have h' : Quotient.mk (Setoid.comap (Subtype.val : momentPartitionBlock p (Quotient.mk p a) → V) q.1)
          ⟨a,rfl⟩ = Quotient.mk _ ⟨b,h₀.symm⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact @Quotient.exact _ (Setoid.comap Subtype.val q.1) _ _ h'
    · intro h
      let c := Quotient.mk p a
      have h₀ : Quotient.mk p b = c := Quotient.sound (q.2 (q.1.symm' h))
      rw [Setoid.ker_def, momentPartitionFamilyMap_val p _ c ⟨a, rfl⟩,
        momentPartitionFamilyMap_val p _ c ⟨b, h₀⟩]
      exact congrArg (Sigma.mk c) (Quotient.sound h)
  right_inv s := by
    funext c
    ext a b
    change (momentPartitionFamilyMap p s a.1 = momentPartitionFamilyMap p s b.1) ↔ s c a b
    rw [momentPartitionFamilyMap_val p s c a, momentPartitionFamilyMap_val p s c b]
    constructor
    · intro h
      exact Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · intro h
      exact congrArg (Sigma.mk c) (Quotient.sound h)

omit [Finite V] in
private theorem momentPartitionRefinement_block_card (p q : Setoid V) (hle : q ≤ p)
    {b : Quotient p} (c : Quotient (Setoid.comap (Subtype.val : momentPartitionBlock p b → V) q)) :
    Nat.card (momentPartitionBlock q (Setoid.sigmaQuotientEquivOfLe hle ⟨b,c⟩)) =
      Nat.card (momentPartitionBlock (Setoid.comap Subtype.val q) c) := by
  induction c using Quotient.inductionOn with
  | h x =>
    have hMk : Setoid.sigmaQuotientEquivOfLe hle
        ⟨b, Quotient.mk (Setoid.comap (Subtype.val : momentPartitionBlock p b → V) q) x⟩ =
        Quotient.mk q x.1 := rfl
    rw [hMk]
    apply Nat.card_congr
    exact {
      toFun := fun y ↦ by
        have h : q y.1 x.1 := Quotient.exact y.2
        exact ⟨⟨y.1, (Quotient.sound (hle h)).trans x.2⟩,
          Quotient.sound (s := Setoid.comap Subtype.val q) h⟩
      invFun := fun y ↦ by
        have h : (Setoid.comap Subtype.val q) y.1 x := Quotient.exact y.2
        exact ⟨y.1.1, Quotient.sound (s := q) h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Refining each block in a product of scalar moment expansions yields
precisely the refinement sum on the full labelled type. -/
theorem momentPartition_prod_refinement {R : Type*} [CommSemiring R] (p : Setoid V) (m c : ℕ → R)
    (h : ∀ b : Quotient p, m (Nat.card (momentPartitionBlock p b)) =
      ∑ q : Setoid (momentPartitionBlock p b), ∏ e : Quotient q, c (Nat.card (momentPartitionBlock q e))) :
    (∏ b : Quotient p, m (Nat.card (momentPartitionBlock p b))) =
      ∑ q ∈ univ.filter (· ≤ p), ∏ e : Quotient q, c (Nat.card (momentPartitionBlock q e)) := by
  classical
  simp_rw [h]
  rw [Fintype.prod_sum, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Fintype.sum_equiv (momentPartitionRefinementEquiv p).symm
  intro s
  obtain ⟨⟨q,hq⟩,rfl⟩ := (momentPartitionRefinementEquiv p).surjective s
  rw [Equiv.symm_apply_apply]
  let F (z : Σ b : Quotient p, Quotient (Setoid.comap (Subtype.val : momentPartitionBlock p b → V) q)) : R :=
    c (Nat.card (momentPartitionBlock (Setoid.comap Subtype.val q) z.2))
  change (∏ b, ∏ e, F ⟨b,e⟩) = ∏ e : Quotient q, c (Nat.card (momentPartitionBlock q e))
  rw [← Fintype.prod_sigma F]
  apply Fintype.prod_equiv (Setoid.sigmaQuotientEquivOfLe hq)
  rintro ⟨b,e⟩
  exact congrArg c (momentPartitionRefinement_block_card p q hq e).symm

/-- The product indexed by partition block sizes is unchanged by
relabelling the underlying finite set. -/
theorem momentPartition_prod_reindex {U R : Type*} [Finite U] [CommMonoid R]
    (e : V ≃ U) (p : Setoid V) (a : ℕ → R) :
    (∏ b : Quotient p, a (Nat.card (momentPartitionBlock p b))) =
      ∏ b : Quotient (diagramPartitionEquiv e p), a (Nat.card (momentPartitionBlock (diagramPartitionEquiv e p) b)) := by
  let q := diagramPartitionEquiv e p
  have hr (x y : V) : p x y ↔ q (e x) (e y) := by
    simp [q, diagramPartitionEquiv, Setoid.comap_rel]
  let eq := Quotient.congr e hr
  apply Fintype.prod_equiv eq
  intro b
  let ef (x : momentPartitionBlock p b) : momentPartitionBlock q (eq b) := ⟨e x.1, congrArg eq x.2⟩
  have hbij : Function.Bijective ef := by
    refine ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y,hy⟩
    have hb : Quotient.mk p (e.symm y) = b := by
      apply eq.injective
      change Quotient.mk q (e (e.symm y)) = eq b
      rw [e.apply_symm_apply]
      exact hy
    exact ⟨⟨e.symm y,hb⟩, Subtype.ext (e.apply_symm_apply y)⟩
  exact congrArg a (Nat.card_congr (Equiv.ofBijective ef hbij))

theorem momentPartitionBlock_card_lt_of_ne_top (p : Setoid V) (hp : p ≠ ⊤) (b : Quotient p) :
    Nat.card (momentPartitionBlock p b) < Nat.card V := by
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (momentPartitionBlock p b) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
  intro hs
  apply hp
  apply top_unique
  intro x y _
  obtain ⟨x',rfl⟩ := hs x
  obtain ⟨y',rfl⟩ := hs y
  exact Quotient.exact (x'.property.trans y'.property.symm)

theorem momentPartition_prod_top [Nonempty V] {R : Type*} [CommMonoid R] (a : ℕ → R) :
    (∏ b : Quotient (⊤ : Setoid V), a (Nat.card (momentPartitionBlock ⊤ b))) = a (Nat.card V) := by
  haveI : Subsingleton (Quotient (⊤ : Setoid V)) := Quotient.subsingleton_iff.mpr rfl
  have hCard (b : Quotient (⊤ : Setoid V)) : Nat.card (momentPartitionBlock ⊤ b) = Nat.card V := by
    apply Nat.card_congr
    exact Equiv.subtypeUnivEquiv (fun _ ↦ Subsingleton.elim _ _)
  letI : Unique (Quotient (⊤ : Setoid V)) := uniqueOfSubsingleton (Quotient.mk ⊤ (Classical.choice ‹Nonempty V›))
  simp only [hCard, Fintype.prod_unique]

def diagonalPartitionCumulant (m : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p : Setoid (Fin n), (diagramPartitionWeight p : ℂ) *
    ∏ b : Quotient p, m (Nat.card (momentPartitionBlock p b))

/-- Diagonal moment-cumulant inversion. The size-zero case is the
empty product, and the positive sizes follow by induction on the
proper blocks, using Möbius inversion only on labelled partitions. -/
theorem momentPartition_diagonal_inversion (m : ℕ → ℂ) (hm : m 0 = 1) (n : ℕ) :
    m n = ∑ p : Setoid (Fin n), ∏ b : Quotient p, diagonalPartitionCumulant m (Nat.card (momentPartitionBlock p b)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    by_cases hn : n = 0
    · subst n
      haveI : Subsingleton (Setoid (Fin 0)) :=
        ⟨fun p q ↦ Setoid.ext fun a _ ↦ Fin.elim0 a⟩
      letI : Unique (Setoid (Fin 0)) := uniqueOfSubsingleton ⊤
      haveI (p : Setoid (Fin 0)) : IsEmpty (Quotient p) :=
        ⟨fun x ↦ Quotient.inductionOn x Fin.elim0⟩
      simp [hm]
    haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let c := diagonalPartitionCumulant m
    let a (p : Setoid (Fin n)) := ∏ b : Quotient p, c (Nat.card (momentPartitionBlock p b))
    have hRef (p : Setoid (Fin n)) (hp : p ≠ ⊤) :
        (∏ b : Quotient p, m (Nat.card (momentPartitionBlock p b))) =
          ∑ q ∈ univ.filter (· ≤ p), a q := by
      refine momentPartition_prod_refinement p m c (fun b ↦ ?_)
      let j := Nat.card (momentPartitionBlock p b)
      have hj : j < n := (momentPartitionBlock_card_lt_of_ne_top p hp b).trans_eq
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
      let e : momentPartitionBlock p b ≃ Fin j := Finite.equivFin _
      rw [ih j hj]
      exact (Fintype.sum_equiv (diagramPartitionEquiv e) _ _ (fun q ↦ momentPartition_prod_reindex e q c)).symm
    have hCard : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have hC : c n = a ⊤ := by simpa only [a, hCard] using (momentPartition_prod_top (V := Fin n) c).symm
    have hTopWeight : (diagramPartitionWeight (⊤ : Setoid (Fin n)) : ℂ) = 1 := by
      rw [diagramPartitionWeight, (quotient_card_one_iff_top _).mpr rfl]
      norm_num [uvPartitionWeight]
    have hC₀ : c n = m n + ∑ p ∈ (univ : Finset (Setoid (Fin n))).erase ⊤,
        (diagramPartitionWeight p : ℂ) * ∑ q ∈ univ.filter (· ≤ p), a q := by
      unfold c diagonalPartitionCumulant
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⊤), add_comm,
        hTopWeight, one_mul, momentPartition_prod_top, hCard]
      congr 1
      exact Finset.sum_congr rfl fun p hp ↦ congrArg (_ * ·) (hRef p (Finset.mem_erase.mp hp).1)
    have hI := diagramPartition_inversion_at_top a
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⊤), add_comm, hTopWeight, one_mul,
      show (univ.filter fun q : Setoid (Fin n) ↦ q ≤ ⊤) = univ by simp, ← hC] at hI
    exact add_right_cancel (hC₀.symm.trans hI.symm)

end PAM4D
