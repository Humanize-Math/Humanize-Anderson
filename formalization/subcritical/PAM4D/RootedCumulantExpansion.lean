import PAM4D.CumulantExpansion
import Mathlib.Data.Finite.Card

/-!
# Rooted finite partitions for the moment–cumulant identity

A term in the distinguished-slot expansion is equivalently a full
partition with either no missing block or one missing block avoiding
the distinguished slot.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V : Type*} [Fintype V]

private abbrev RootedOmission (p : Setoid (Option V)) :=
  Option {b : Quotient p // b ≠ Quotient.mk p none}

private def rootSideEmbed (A : Finset V) : Option {v : V // v ∈ A} → Option V :=
  Option.map Subtype.val

omit [Fintype V] in
private theorem rootSideEmbed_injective (A : Finset V) : Function.Injective (rootSideEmbed A) :=
  Option.map_injective Subtype.val_injective

private def rootedOmissionTag (p : Setoid (Option V)) (o : RootedOmission p) :
    Option (Quotient p) := o.map Subtype.val

private def rootedKeptSlots (p : Setoid (Option V)) (o : RootedOmission p) : Finset V :=
  univ.filter fun v ↦ rootedOmissionTag p o ≠ some (Quotient.mk p (some v))

private theorem mem_rootedKeptSlots {p : Setoid (Option V)} {o : RootedOmission p} {v : V} :
    v ∈ rootedKeptSlots p o ↔ rootedOmissionTag p o ≠ some (Quotient.mk p (some v)) := by
  simp [rootedKeptSlots]

omit [Fintype V] in
private theorem rootedOmissionTag_not_root (p : Setoid (Option V)) (o : RootedOmission p) :
    rootedOmissionTag p o ≠ some (Quotient.mk p none) := by
  cases o with
  | none => exact Option.noConfusion
  | some b =>
    exact fun h ↦ b.2 (Option.some.inj h)

private theorem rootSideEmbed_kept_iff (p : Setoid (Option V)) (o : RootedOmission p)
    (x : Option V) :
    (∃ y, rootSideEmbed (rootedKeptSlots p o) y = x) ↔
      rootedOmissionTag p o ≠ some (Quotient.mk p x) := by
  cases x with
  | none =>
    exact ⟨fun _ ↦ rootedOmissionTag_not_root p o, fun _ ↦ ⟨none, rfl⟩⟩
  | some x =>
    refine ⟨?_, fun h ↦ ⟨some ⟨x, mem_rootedKeptSlots.mpr h⟩, rfl⟩⟩
    rintro ⟨y, hy⟩
    cases y with
    | none => cases hy
    | some y =>
      have he : y.1 = x := Option.some.inj hy
      rw [← he]
      exact mem_rootedKeptSlots.mp y.2

private def rootedRestrict (p : Setoid (Option V)) (o : RootedOmission p) :
    Setoid (Option {v : V // v ∈ rootedKeptSlots p o}) :=
  Setoid.comap (rootSideEmbed (rootedKeptSlots p o)) p

private def rootedExtendLabel (A : Finset V) (q : Setoid (Option {v : V // v ∈ A})) :
    Option V → Option (Quotient q)
  | none => some (Quotient.mk q none)
  | some v => if h : v ∈ A then some (Quotient.mk q (some ⟨v, h⟩)) else none

private def rootedExtend (A : Finset V) (q : Setoid (Option {v : V // v ∈ A})) :
    Setoid (Option V) := Setoid.ker (rootedExtendLabel A q)

omit [Fintype V] in
private theorem rootedExtendLabel_embed (A : Finset V) (q : Setoid (Option {v : V // v ∈ A}))
    (x : Option {v : V // v ∈ A}) :
    rootedExtendLabel A q (rootSideEmbed A x) = some (Quotient.mk q x) := by
  cases x with
  | none => rfl
  | some v => simp [rootedExtendLabel, rootSideEmbed, v.2]

omit [Fintype V] in
private theorem rootedExtend_restrict (A : Finset V) (q : Setoid (Option {v : V // v ∈ A})) :
    Setoid.comap (rootSideEmbed A) (rootedExtend A q) = q := by
  ext x y
  change rootedExtendLabel A q (rootSideEmbed A x) =
    rootedExtendLabel A q (rootSideEmbed A y) ↔ q x y
  simp only [rootedExtendLabel_embed, Option.some_inj, Quotient.eq]

private def rootedRestrictPair :
    (Σ p : Setoid (Option V), RootedOmission p) →
      Σ A : Finset V, Setoid (Option {v : V // v ∈ A}) :=
  fun ⟨p, o⟩ ↦ ⟨rootedKeptSlots p o, rootedRestrict p o⟩

private theorem rootedRestrictPair_surjective :
    Function.Surjective (rootedRestrictPair (V := V)) := by
  rintro ⟨A, q⟩
  let p := rootedExtend A q
  by_cases h : ∃ v : V, v ∉ A
  · obtain ⟨x, hx⟩ := h
    have hroot : Quotient.mk p (some x) ≠ Quotient.mk p none := by
      intro he
      have hbad := Quotient.exact he
      change rootedExtendLabel A q (some x) = rootedExtendLabel A q none at hbad
      simp [rootedExtendLabel, hx] at hbad
    let o : RootedOmission p := some ⟨Quotient.mk p (some x), hroot⟩
    refine ⟨⟨p, o⟩, ?_⟩
    have he : rootedKeptSlots p o = A := by
      ext v
      rw [mem_rootedKeptSlots]
      change some (Quotient.mk p (some x)) ≠ some (Quotient.mk p (some v)) ↔ v ∈ A
      rw [ne_eq, Option.some_inj, Quotient.eq]
      change rootedExtendLabel A q (some x) ≠ rootedExtendLabel A q (some v) ↔ v ∈ A
      by_cases hv : v ∈ A <;> simp [rootedExtendLabel, hx, hv]
    rw [show rootedRestrictPair ⟨p, o⟩ =
      ⟨rootedKeptSlots p o, Setoid.comap (rootSideEmbed (rootedKeptSlots p o)) p⟩ from rfl, he]
    exact congrArg (Sigma.mk A) (rootedExtend_restrict A q)
  · have hA : A = univ := by
      ext v
      simpa only [Finset.mem_univ, iff_true] using not_not.mp (fun hv ↦ h ⟨v, hv⟩)
    refine ⟨⟨p, none⟩, ?_⟩
    have he : rootedKeptSlots p none = A := by
      rw [hA]
      ext v
      simp [mem_rootedKeptSlots, rootedOmissionTag]
    rw [show rootedRestrictPair ⟨p, none⟩ =
      ⟨rootedKeptSlots p none, Setoid.comap (rootSideEmbed (rootedKeptSlots p none)) p⟩ from rfl, he]
    exact congrArg (Sigma.mk A) (rootedExtend_restrict A q)

omit [Fintype V] in
private theorem restrictPair_rel {A B : Finset V} {p q : Setoid (Option V)}
    (h : (⟨A, Setoid.comap (rootSideEmbed A) p⟩ :
      Σ A : Finset V, Setoid (Option {v : V // v ∈ A})) =
        ⟨B, Setoid.comap (rootSideEmbed B) q⟩)
    (x y : Option {v : V // v ∈ A}) :
    p (rootSideEmbed A x) (rootSideEmbed A y) ↔ q (rootSideEmbed A x) (rootSideEmbed A y) := by
  have hAB : A = B := congrArg Sigma.fst h
  subst B
  have he : Setoid.comap (rootSideEmbed A) p = Setoid.comap (rootSideEmbed A) q :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact Setoid.ext_iff.mp he x y

private theorem rootedRestrictPair_injective :
    Function.Injective (rootedRestrictPair (V := V)) := by
  rintro ⟨p, o⟩ ⟨q, c⟩ h
  have hA : rootedKeptSlots p o = rootedKeptSlots q c := congrArg Sigma.fst h
  have hk (x : Option V) : rootedOmissionTag p o ≠ some (Quotient.mk p x) ↔
      rootedOmissionTag q c ≠ some (Quotient.mk q x) := by
    rw [← rootSideEmbed_kept_iff, ← rootSideEmbed_kept_iff, hA]
  have hpq : p = q := by
    ext x y
    by_cases hx : rootedOmissionTag p o ≠ some (Quotient.mk p x)
    · by_cases hy : rootedOmissionTag p o ≠ some (Quotient.mk p y)
      · obtain ⟨x₀, rfl⟩ := (rootSideEmbed_kept_iff p o x).mpr hx
        obtain ⟨y₀, rfl⟩ := (rootSideEmbed_kept_iff p o y).mpr hy
        exact restrictPair_rel h x₀ y₀
      · have hy' := not_not.mp hy
        have hqy : rootedOmissionTag q c = some (Quotient.mk q y) :=
          not_not.mp (mt (hk y).mpr hy)
        exact ⟨fun hp ↦ (hx (hy'.trans (congrArg some (Quotient.sound hp).symm))).elim,
          fun hq ↦ ((hk x).mp hx (hqy.trans (congrArg some (Quotient.sound hq).symm))).elim⟩
    · by_cases hy : rootedOmissionTag p o ≠ some (Quotient.mk p y)
      · have hx' := not_not.mp hx
        have hqx : rootedOmissionTag q c = some (Quotient.mk q x) :=
          not_not.mp (mt (hk x).mpr hx)
        exact ⟨fun hp ↦ (hy (hx'.trans (congrArg some (Quotient.sound hp)))).elim,
          fun hq ↦ ((hk y).mp hy (hqx.trans (congrArg some (Quotient.sound hq)))).elim⟩
      · have hp : p x y :=
          Quotient.exact (Option.some.inj ((not_not.mp hx).symm.trans (not_not.mp hy)))
        have hq : q x y := Quotient.exact (Option.some.inj
          ((not_not.mp (mt (hk x).mpr hx)).symm.trans (not_not.mp (mt (hk y).mpr hy))))
        exact ⟨fun _ ↦ hq, fun _ ↦ hp⟩
  subst q
  have ht (b : Quotient p) : rootedOmissionTag p o = some b ↔ rootedOmissionTag p c = some b := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep b
    exact not_iff_not.mp (hk x)
  have hTag : rootedOmissionTag p o = rootedOmissionTag p c := by
    cases ho : rootedOmissionTag p o with
    | none =>
      cases hc : rootedOmissionTag p c with
      | none => rfl
      | some b =>
        have hbad := (ht b).mpr hc
        rw [ho] at hbad
        cases hbad
    | some b => exact (ht b).mp ho |>.symm
  have hoc : o = c := (Option.map_injective Subtype.val_injective) hTag
  subst c
  rfl

private def rootedRestrictEquiv :
    (Σ p : Setoid (Option V), RootedOmission p) ≃
      Σ A : Finset V, Setoid (Option {v : V // v ∈ A}) :=
  Equiv.ofBijective rootedRestrictPair ⟨rootedRestrictPair_injective, rootedRestrictPair_surjective⟩

private def keptBlockMap (p : Setoid (Option V)) (o : RootedOmission p) :
    Quotient (rootedRestrict p o) → {b : Quotient p // rootedOmissionTag p o ≠ some b} :=
  Quotient.lift (fun x ↦ ⟨Quotient.mk p (rootSideEmbed (rootedKeptSlots p o) x),
    (rootSideEmbed_kept_iff p o _).mp ⟨x, rfl⟩⟩)
      (fun _ _ h ↦ Subtype.ext (Quotient.sound h))

private theorem keptBlockMap_mk (p : Setoid (Option V)) (o : RootedOmission p)
    (x : Option {v : V // v ∈ rootedKeptSlots p o}) :
    (keptBlockMap p o (Quotient.mk (rootedRestrict p o) x)).1 =
      Quotient.mk p (rootSideEmbed (rootedKeptSlots p o) x) := rfl

private def keptBlockEquiv (p : Setoid (Option V)) (o : RootedOmission p) :
    Quotient (rootedRestrict p o) ≃ {b : Quotient p // rootedOmissionTag p o ≠ some b} := by
  refine Equiv.ofBijective (keptBlockMap p o) ⟨?_, ?_⟩
  · intro l r
    refine Quotient.inductionOn₂ l r (fun x y h ↦ ?_)
    apply Quotient.sound
    have he := congrArg Subtype.val h
    change Quotient.mk p (rootSideEmbed (rootedKeptSlots p o) x) =
      Quotient.mk p (rootSideEmbed (rootedKeptSlots p o) y) at he
    change p (rootSideEmbed (rootedKeptSlots p o) x) (rootSideEmbed (rootedKeptSlots p o) y)
    exact Quotient.exact he
  · rintro ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep b
    obtain ⟨y, rfl⟩ := (rootSideEmbed_kept_iff p o x).mpr hb
    exact ⟨Quotient.mk (rootedRestrict p o) y, Subtype.ext rfl⟩

private abbrev RootedFiber {X : Type*} (p : Setoid X) (b : Quotient p) :=
  {x : X // Quotient.mk p x = b}

private def keptFiberEquiv (p : Setoid (Option V)) (o : RootedOmission p)
    (b : Quotient (rootedRestrict p o)) :
    RootedFiber (rootedRestrict p o) b ≃ RootedFiber p (keptBlockMap p o b).1 := by
  let e (x : RootedFiber (rootedRestrict p o) b) : RootedFiber p (keptBlockMap p o b).1 :=
    ⟨rootSideEmbed (rootedKeptSlots p o) x.1, congrArg (fun r ↦ (keptBlockMap p o r).1) x.2⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro x y he
    exact Subtype.ext (rootSideEmbed_injective _ (congrArg Subtype.val he))
  · rintro ⟨y, hy⟩
    have hkeep : rootedOmissionTag p o ≠ some (Quotient.mk p y) :=
      hy ▸ (keptBlockMap p o b).2
    obtain ⟨x, rfl⟩ := (rootSideEmbed_kept_iff p o y).mpr hkeep
    have hxb : Quotient.mk (rootedRestrict p o) x = b :=
      (keptBlockEquiv p o).injective (Subtype.ext hy)
    exact ⟨⟨x, hxb⟩, Subtype.ext rfl⟩

private def omittedFiberEquiv (p : Setoid (Option V))
    (b : {q : Quotient p // q ≠ Quotient.mk p none}) :
    {v : V // v ∉ rootedKeptSlots p (some b)} ≃ RootedFiber p b.1 := by
  let e (v : {v : V // v ∉ rootedKeptSlots p (some b)}) : RootedFiber p b.1 :=
    ⟨some v.1, by
      have h := not_not.mp (mt (mem_rootedKeptSlots (p := p) (o := some b) (v := v.1)).mpr v.2)
      exact (Option.some.inj h).symm⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro x y he
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val he))
  · rintro ⟨x, hx⟩
    cases x with
    | none => exact (b.2 hx.symm).elim
    | some x =>
      refine ⟨⟨x, ?_⟩, Subtype.ext rfl⟩
      intro hm
      exact (mem_rootedKeptSlots.mp hm) (congrArg some hx.symm)

noncomputable local instance rootedFintypePartitions (X : Type*) [Finite X] :
    Fintype (Setoid X) := diagramPartitionsFintype X

noncomputable local instance rootedFintypeBlocks {X : Type*} [Finite X] (p : Setoid X) :
    Fintype (Quotient p) := Fintype.ofFinite _

variable {R 𝕜 : Type*} [CommRing R] [CommRing 𝕜] [Algebra 𝕜 R]

private def partitionMoment {X : Type*} [Fintype X]
    (E : R →ₗ[𝕜] 𝕜) (Z : X → R) (p : Setoid X) : 𝕜 :=
  ∏ b : Quotient p, E (∏ x : RootedFiber p b, Z x.1)

private theorem partitionMoment_rooted_factor (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1)
    (Z : Option V → R) (p : Setoid (Option V)) (o : RootedOmission p) :
    partitionMoment E (Z ∘ rootSideEmbed (rootedKeptSlots p o)) (rootedRestrict p o) *
      E (∏ x : {v : V // v ∉ rootedKeptSlots p o}, Z (some x.1)) =
        partitionMoment E Z p := by
  let m (b : Quotient p) : 𝕜 := E (∏ x : RootedFiber p b, Z x.1)
  have hr :
      partitionMoment E (Z ∘ rootSideEmbed (rootedKeptSlots p o)) (rootedRestrict p o) =
        ∏ b : {b : Quotient p // rootedOmissionTag p o ≠ some b}, m b.1 := by
    unfold partitionMoment
    rw [← (keptBlockEquiv p o).prod_comp (fun b ↦ m b.1)]
    refine Finset.prod_congr rfl fun b _ ↦ congrArg E ?_
    exact (keptFiberEquiv p o b).prod_comp (fun x ↦ Z x.1)
  rw [hr]
  cases o with
  | none =>
    have hfalse (x : V) : ¬ x ∉ rootedKeptSlots p (none : RootedOmission p) := by
      simp [mem_rootedKeptSlots, rootedOmissionTag]
    haveI : IsEmpty {v : V // v ∉ rootedKeptSlots p (none : RootedOmission p)} :=
      ⟨fun v ↦ hfalse v.1 v.2⟩
    have hprod : (∏ x : {v : V // v ∉ rootedKeptSlots p (none : RootedOmission p)},
        Z (some x.1)) = 1 := by
      rw [Finset.univ_eq_empty, Finset.prod_empty]
    rw [hprod, hE, mul_one]
    let e : {b : Quotient p // rootedOmissionTag p (none : RootedOmission p) ≠ some b} ≃ Quotient p :=
      Equiv.subtypeUnivEquiv (fun _ ↦ Option.noConfusion)
    exact e.prod_comp m
  | some b =>
    have hEprod :
        E (∏ x : {v : V // v ∉ rootedKeptSlots p (some b)}, Z (some x.1)) = m b.1 :=
      congrArg E ((omittedFiberEquiv p b).prod_comp (fun x ↦ Z x.1))
    rw [hEprod]
    let e : {q : Quotient p // rootedOmissionTag p (some b) ≠ some q} ≃
        {q : Quotient p // q ≠ b.1} :=
      Equiv.subtypeEquivRight (fun q ↦ by
        change some b.1 ≠ some q ↔ q ≠ b.1
        simp only [ne_eq, Option.some_inj, eq_comm])
    rw [show (∏ q : {q : Quotient p // rootedOmissionTag p (some b) ≠ some q}, m q.1) =
      ∏ q : {q : Quotient p // q ≠ b.1}, m q.1 from e.prod_comp (fun q ↦ m q.1)]
    change (∏ q : {q : Quotient p // q ≠ b.1}, m q.1) * m b.1 = ∏ q, m q
    rw [Fintype.prod_eq_mul_prod_subtype_ne m b.1, mul_comm]

private theorem rootedRestrict_card_none (p : Setoid (Option V)) :
    Nat.card (Quotient (rootedRestrict p none)) = Nat.card (Quotient p) := by
  let e : {b : Quotient p // rootedOmissionTag p (none : RootedOmission p) ≠ some b} ≃ Quotient p :=
    Equiv.subtypeUnivEquiv (fun _ ↦ Option.noConfusion)
  exact Nat.card_congr ((keptBlockEquiv p none).trans e)

private theorem rootedRestrict_card_some (p : Setoid (Option V))
    (b : {q : Quotient p // q ≠ Quotient.mk p none}) :
    Nat.card (Quotient (rootedRestrict p (some b))) + 1 = Nat.card (Quotient p) := by
  let e : {q : Quotient p // rootedOmissionTag p (some b) ≠ some q} ≃
      {q : Quotient p // q ≠ b.1} :=
    Equiv.subtypeEquivRight (fun q ↦ by
      change some b.1 ≠ some q ↔ q ≠ b.1
      simp only [ne_eq, Option.some_inj, eq_comm])
  rw [Nat.card_congr ((keptBlockEquiv p (some b)).trans e), ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe b.1)

/-- Summing the coefficients from all admissible single-block omissions
keeps only the one-block full partition. -/
private theorem rootedOmission_weight_sum (p : Setoid (Option V)) :
    ∑ o : RootedOmission p, diagramPartitionWeight (rootedRestrict p o) =
      if Nat.card (Quotient p) = 1 then 1 else 0 := by
  let n := Nat.card {q : Quotient p // q ≠ Quotient.mk p none}
  have hc : Nat.card (Quotient p) = n + 1 := by
    rw [← Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk p none)), Finite.card_option]
  have hs (b : {q : Quotient p // q ≠ Quotient.mk p none}) :
      Nat.card (Quotient (rootedRestrict p (some b))) = n := by
    have h := rootedRestrict_card_some p b
    rw [hc] at h
    omega
  rw [Fintype.sum_option]
  simp only [diagramPartitionWeight, rootedRestrict_card_none, hc, hs,
    Nat.add_sub_cancel, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  change uvPartitionWeight n + (n : ℤ) * uvPartitionWeight (n - 1) =
    if n + 1 = 1 then 1 else 0
  cases n with
  | zero => simp [uvPartitionWeight]
  | succ k =>
    rw [uvPartitionWeight_succ, Nat.add_sub_cancel, if_neg (by omega)]
    push_cast
    ring

private theorem rootedPartition_card_one_iff_top (p : Setoid (Option V)) :
    Nat.card (Quotient p) = 1 ↔ p = ⊤ := by
  constructor
  · intro h
    have hQ : Subsingleton (Quotient p) :=
      (Finite.card_le_one_iff_subsingleton).mp h.le
    apply top_unique
    intro x y _
    exact Quotient.exact (hQ.elim (Quotient.mk p x) (Quotient.mk p y))
  · rintro rfl
    letI : Unique (Quotient (⊤ : Setoid (Option V))) :=
      ⟨⟨Quotient.mk (⊤ : Setoid (Option V)) none⟩,
        fun q ↦ Quotient.inductionOn q (fun _ ↦ Quotient.sound trivial)⟩
    exact Nat.card_unique

private theorem partitionMoment_top (E : R →ₗ[𝕜] 𝕜) (Z : Option V → R) :
    partitionMoment E Z (⊤ : Setoid (Option V)) = E (∏ x : Option V, Z x) := by
  letI : Unique (Quotient (⊤ : Setoid (Option V))) :=
    ⟨⟨Quotient.mk (⊤ : Setoid (Option V)) none⟩,
      fun q ↦ Quotient.inductionOn q (fun _ ↦ Quotient.sound trivial)⟩
  unfold partitionMoment
  rw [Fintype.prod_unique]
  refine congrArg E ((Equiv.subtypeUnivEquiv
    (fun x : Option V ↦ Subsingleton.elim (Quotient.mk (⊤ : Setoid (Option V)) x) default)).prod_comp Z)

/-- Expose the block containing the distinguished slot of an actual
moment. Its complement remains a single moment, and the block itself is
the finite moment-cumulant sum from the original definition. -/
theorem finiteMomentCumulant_rooted_expansion (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1)
    (Z : Option V → R) :
    (∑ A : Finset V,
      finiteMomentCumulant E (Z ∘ (Option.map Subtype.val : Option {v : V // v ∈ A} → Option V)) *
        E (∏ x : {v : V // v ∉ A}, Z (some x.1))) = E (∏ x : Option V, Z x) := by
  let M (ap : Σ A : Finset V, Setoid (Option {v : V // v ∈ A})) :=
    (diagramPartitionWeight ap.2 : 𝕜) *
      partitionMoment E (Z ∘ rootSideEmbed ap.1) ap.2 *
        E (∏ x : {v : V // v ∉ ap.1}, Z (some x.1))
  calc
    _ = ∑ ap, M ap := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro A _
      rw [finiteMomentCumulant, Finset.sum_mul]
      rfl
    _ = ∑ po : Σ p : Setoid (Option V), RootedOmission p,
        (diagramPartitionWeight (rootedRestrict po.1 po.2) : 𝕜) * partitionMoment E Z po.1 := by
      rw [← (rootedRestrictEquiv (V := V)).sum_comp M]
      refine Finset.sum_congr rfl fun po _ ↦ ?_
      rcases po with ⟨p, o⟩
      change (diagramPartitionWeight (rootedRestrict p o) : 𝕜) *
          partitionMoment E (Z ∘ rootSideEmbed (rootedKeptSlots p o)) (rootedRestrict p o) *
            E (∏ x : {v : V // v ∉ rootedKeptSlots p o}, Z (some x.1)) = _
      rw [mul_assoc, partitionMoment_rooted_factor E hE]
    _ = ∑ p : Setoid (Option V), (if p = ⊤ then 1 else 0 : 𝕜) * partitionMoment E Z p := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (∑ o : RootedOmission p,
        (diagramPartitionWeight (rootedRestrict p o) : 𝕜) * partitionMoment E Z p) = _
      rw [← Finset.sum_mul, ← Int.cast_sum, rootedOmission_weight_sum]
      by_cases hp : p = ⊤
      · rw [if_pos hp, if_pos ((rootedPartition_card_one_iff_top p).mpr hp), Int.cast_one]
      · rw [if_neg hp, if_neg (mt (rootedPartition_card_one_iff_top p).mp hp), Int.cast_zero]
    _ = _ := by
      simp [ite_mul, partitionMoment_top]

/-- Relabeling the finite argument slots preserves the actual cumulant. -/
theorem finiteMomentCumulant_reindex {U : Type*} [Fintype U]
    (E : R →ₗ[𝕜] 𝕜) (e : V ≃ U) (Z : U → R) :
    finiteMomentCumulant E (Z ∘ e) = finiteMomentCumulant E Z := by
  unfold finiteMomentCumulant
  apply Fintype.sum_equiv (diagramPartitionEquiv e)
  intro p
  rw [show diagramPartitionWeight (diagramPartitionEquiv e p) = diagramPartitionWeight p from
    congrArg (fun n : ℕ ↦ uvPartitionWeight (n - 1)) (diagramPartitionEquiv_card e p)]
  congr 1
  let q := diagramPartitionEquiv e p
  have hr (x y : V) : p x y ↔ q (e x) (e y) := by
    simp [q, diagramPartitionEquiv, Setoid.comap_rel]
  let eq := Quotient.congr e hr
  apply Fintype.prod_equiv eq
  intro b
  let ef (x : RootedFiber p b) : RootedFiber q (eq b) :=
    ⟨e x.1, congrArg eq x.2⟩
  have hbij : Function.Bijective ef := by
    refine ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    have hb : Quotient.mk p (e.symm y) = b := by
      apply eq.injective
      change Quotient.mk q (e (e.symm y)) = eq b
      rw [e.apply_symm_apply]
      exact hy
    exact ⟨⟨e.symm y, hb⟩, Subtype.ext (e.apply_symm_apply y)⟩
  exact congrArg E ((Equiv.ofBijective ef hbij).prod_comp (fun y ↦ Z y.1))

private def optionSubtypeWithRoot {P : Option V → Prop} {Q : V → Prop}
    (hroot : P none) (hside : ∀ v, P (some v) ↔ Q v) :
    Option {v : V // Q v} ≃ {o : Option V // P o} where
  toFun
    | none => ⟨none, hroot⟩
    | some v => ⟨some v.1, (hside _).mpr v.2⟩
  invFun
    | ⟨none, _⟩ => none
    | ⟨some v, hv⟩ => some ⟨v, (hside _).mp hv⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_ | v, hv⟩ <;> rfl

private def optionSubtypeWithoutRoot {P : Option V → Prop} {Q : V → Prop}
    (hroot : ¬ P none) (hside : ∀ v, P (some v) ↔ Q v) :
    {v : V // Q v} ≃ {o : Option V // P o} := by
  refine Equiv.ofBijective (fun v ↦ ⟨some v.1, (hside _).mpr v.2⟩) ⟨?_, ?_⟩
  · intro x y he
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val he))
  · rintro ⟨_ | v, hv⟩
    · exact (hroot hv).elim
    · exact ⟨⟨v, (hside _).mp hv⟩, rfl⟩

private def optionFinsetEquiv : Bool × Finset V ≃ Finset (Option V) where
  toFun s := if s.1 then s.2.insertNone else s.2.map Function.Embedding.some
  invFun s := (decide (none ∈ s), s.eraseNone)
  left_inv := by
    rintro ⟨b, s⟩
    cases b <;> simp
  right_inv s := by
    by_cases h : none ∈ s
    · simp [h]
    · simp [h]

/-- The cumulant with one marked slot and ordinary slots in a finite set. -/
def oneRootCumulant (E : R →ₗ[𝕜] 𝕜) (x : R) (Z : V → R) (A : Finset V) : 𝕜 :=
  finiteMomentCumulant E (fun s : Option {v : V // v ∈ A} ↦ s.elim x (fun v ↦ Z v.1))

/-- The cumulant with two marked slots and ordinary slots in a finite set. -/
def twoRootCumulant (E : R →ₗ[𝕜] 𝕜) (x y : R) (Z : V → R) (A : Finset V) : 𝕜 :=
  finiteMomentCumulant E (fun s : Option (Option {v : V // v ∈ A}) ↦
    s.elim x (fun t ↦ t.elim y (fun v ↦ Z v.1)))

private def twoRootFamily (x y : R) (Z : V → R) (s : Option (Option V)) : R :=
  s.elim x (fun t ↦ t.elim y Z)

omit [Fintype V] in
private theorem keptCumulant_withSecond (E : R →ₗ[𝕜] 𝕜) (x y : R) (Z : V → R) (A : Finset V) :
    finiteMomentCumulant E (twoRootFamily x y Z ∘ rootSideEmbed A.insertNone) =
      twoRootCumulant E x y Z A := by
  let e : Option {v : V // v ∈ A} ≃ {o : Option V // o ∈ A.insertNone} :=
    optionSubtypeWithRoot (none_mem_insertNone) (fun _ ↦ some_mem_insertNone)
  rw [← finiteMomentCumulant_reindex E (Equiv.optionCongr e)]
  congr 1
  funext s
  rcases s with _ | (_ | v) <;> rfl

omit [Fintype V] in
private theorem keptCumulant_withoutSecond (E : R →ₗ[𝕜] 𝕜) (x y : R) (Z : V → R) (A : Finset V) :
    finiteMomentCumulant E (twoRootFamily x y Z ∘ rootSideEmbed (A.map Function.Embedding.some)) =
      oneRootCumulant E x Z A := by
  let e : {v : V // v ∈ A} ≃ {o : Option V // o ∈ A.map Function.Embedding.some} :=
    optionSubtypeWithoutRoot (by simp) (fun _ ↦ by simp)
  rw [← finiteMomentCumulant_reindex E (Equiv.optionCongr e)]
  congr 1
  funext s
  cases s <;> rfl

private theorem omittedMoment_withSecond (x y : R) (Z : V → R) (A : Finset V) :
    (∏ o : {o : Option V // o ∉ A.insertNone}, twoRootFamily x y Z (some o.1)) =
      ∏ v : {v : V // v ∉ A}, Z v.1 := by
  let e : {v : V // v ∉ A} ≃ {o : Option V // o ∉ A.insertNone} :=
    optionSubtypeWithoutRoot (by simp) (fun _ ↦ by simp)
  exact (e.prod_comp (fun o ↦ twoRootFamily x y Z (some o.1))).symm

private theorem omittedMoment_withoutSecond (x y : R) (Z : V → R) (A : Finset V) :
    (∏ o : {o : Option V // o ∉ A.map Function.Embedding.some}, twoRootFamily x y Z (some o.1)) =
      y * ∏ v : {v : V // v ∉ A}, Z v.1 := by
  let e : Option {v : V // v ∉ A} ≃ {o : Option V // o ∉ A.map Function.Embedding.some} :=
    optionSubtypeWithRoot (by simp) (fun _ ↦ by simp)
  rw [← e.prod_comp, Fintype.prod_option]
  rfl

private def rootedMomentSummand (E : R →ₗ[𝕜] 𝕜) (Z : Option V → R) (A : Finset V) : 𝕜 :=
  finiteMomentCumulant E (Z ∘ rootSideEmbed A) *
    E (∏ x : {v : V // v ∉ A}, Z (some x.1))

private theorem rootedMomentSummand_sum (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1) (Z : Option V → R) :
    ∑ A : Finset V, rootedMomentSummand E Z A = E (∏ s : Option V, Z s) :=
  finiteMomentCumulant_rooted_expansion E hE Z

private theorem product_fintype_irrel {X : Type*} (i j : Fintype X) (g : X → R) :
    (∏ x ∈ @Finset.univ X i, g x) = ∏ x ∈ @Finset.univ X j, g x := by
  rw [Subsingleton.elim i j]

theorem finiteMomentCumulant_one_root_expansion (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1)
    (x : R) (Z : V → R) :
    E (x * ∏ v : V, Z v) =
      ∑ A : Finset V, oneRootCumulant E x Z A * E (∏ v : {v : V // v ∉ A}, Z v.1) := by
  let F (s : Option V) := s.elim x Z
  have hv : (∏ s : Option V, F s) = x * ∏ v : V, Z v := by
    simp only [Fintype.prod_option, F, Option.elim_none, Option.elim_some]
  calc
    _ = E (∏ s : Option V, F s) := congrArg E hv.symm
    _ = ∑ A : Finset V, rootedMomentSummand E F A := (rootedMomentSummand_sum E hE F).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      change finiteMomentCumulant E (F ∘ rootSideEmbed A) * E (∏ v : {v : V // v ∉ A}, Z v.1) = _
      have hkeep : finiteMomentCumulant E (F ∘ rootSideEmbed A) = oneRootCumulant E x Z A := by
        unfold oneRootCumulant
        congr 1
        funext s
        cases s <;> rfl
      exact congrArg (fun c ↦ c * E (∏ v : {v : V // v ∉ A}, Z v.1)) hkeep

/-- The exact moment expansion with two marked slots. The first sum is
for one common cumulant block; the second keeps the second slot in the
complementary moment and hence accounts for two distinct blocks. -/
theorem finiteMomentCumulant_two_root_expansion (E : R →ₗ[𝕜] 𝕜) (hE : E 1 = 1)
    (x y : R) (Z : V → R) :
    E (x * (y * ∏ v : V, Z v)) =
      (∑ A : Finset V, twoRootCumulant E x y Z A * E (∏ v : {v : V // v ∉ A}, Z v.1)) +
      ∑ A : Finset V, oneRootCumulant E x Z A * E (y * ∏ v : {v : V // v ∉ A}, Z v.1) := by
  let f := rootedMomentSummand (V := Option V) E (twoRootFamily x y Z)
  have hsum : (∑ A : Finset (Option V), f A) = E (x * (y * ∏ v : V, Z v)) := by
    have hv : (∏ s : Option (Option V), twoRootFamily x y Z s) = x * (y * ∏ v : V, Z v) := by
      simp only [Fintype.prod_option, twoRootFamily, Option.elim_none, Option.elim_some]
    exact (rootedMomentSummand_sum E hE (twoRootFamily x y Z)).trans (congrArg E hv)
  have hWith (A : Finset V) : f A.insertNone =
      twoRootCumulant E x y Z A * E (∏ v : {v : V // v ∉ A}, Z v.1) := by
    simp only [f, rootedMomentSummand, keptCumulant_withSecond]
    exact congrArg (fun w : R ↦ twoRootCumulant E x y Z A * E w)
      ((product_fintype_irrel _ _ (fun o : {o : Option V // o ∉ A.insertNone} ↦
        twoRootFamily x y Z (some o.1))).trans (omittedMoment_withSecond x y Z A))
  have hWithout (A : Finset V) : f (A.map Function.Embedding.some) =
      oneRootCumulant E x Z A * E (y * ∏ v : {v : V // v ∉ A}, Z v.1) := by
    simp only [f, rootedMomentSummand, keptCumulant_withoutSecond]
    exact congrArg (fun w : R ↦ oneRootCumulant E x Z A * E w)
      ((product_fintype_irrel _ _ (fun o : {o : Option V // o ∉ A.map Function.Embedding.some} ↦
        twoRootFamily x y Z (some o.1))).trans (omittedMoment_withoutSecond x y Z A))
  calc
    _ = ∑ A : Finset (Option V), f A := hsum.symm
    _ = ∑ bs : Bool × Finset V, f (optionFinsetEquiv bs) :=
      ((optionFinsetEquiv (V := V)).sum_comp f).symm
    _ = (∑ A : Finset V, f A.insertNone) + ∑ A : Finset V, f (A.map Function.Embedding.some) := by
      rw [Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_pair (by decide)]
      rfl
    _ = _ := by simp_rw [hWith, hWithout]

end PAM4D
