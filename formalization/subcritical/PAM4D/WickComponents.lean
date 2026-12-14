import PAM4D.DiagramFubini
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Finite.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cancellation of disconnected Wick diagrams

Partitions of the chain slots are represented by their same-block setoids.
A compatible partition descends to the connected components of a pairing.
-/

open Finset MeasureTheory

namespace PAM4D

section Components

variable {V : Type*}

/-- The covariance graph equates exactly the slots in the same connected
    component. Ordered storage of paired endpoints does not affect this. -/
def diagramComponents [DecidableEq V] (edges : Finset (V × V)) : Setoid V :=
  Relation.EqvGen.setoid (fun a b => (a, b) ∈ edges)

theorem uvReach_trans {edges : Finset (V × V)} {a b c : V}
    (hab : UVReach edges a b) (hbc : UVReach edges b c) : UVReach edges a c := by
  induction hbc with
  | root => exact hab
  | step _ he hdir ih => exact UVReach.step ih he hdir

theorem uvReach_symm {edges : Finset (V × V)} {a b : V} (h : UVReach edges a b) : UVReach edges b a := by
  induction h with
  | root => exact .root
  | step _ he hdir ih => exact uvReach_trans (.step .root he hdir.symm) ih

theorem diagramComponents_rel_iff [DecidableEq V] {edges : Finset (V × V)} {a b : V} :
    (diagramComponents edges) a b ↔ UVReach edges a b := by
  constructor
  · intro h
    change Relation.EqvGen (fun u v => (u, v) ∈ edges) a b at h
    induction h with
    | rel x y h => exact .step .root h (Or.inl rfl)
    | refl => exact .root
    | symm _ _ _ ih => exact uvReach_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact uvReach_trans ih₁ ih₂
  · intro h
    induction h with
    | root => exact Relation.EqvGen.refl _
    | @step u v e _ he hdir ih =>
      have hStep : (diagramComponents edges) u v := by
        rcases hdir with rfl | rfl
        · exact Relation.EqvGen.rel _ _ he
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ he)
      exact (diagramComponents edges).trans' ih hStep

/-- A Wick pairing appears in a partition's moment product exactly when
    every covariance edge stays in a block of the partition. Equivalently,
    each connected component lies entirely in one block. -/
theorem diagramPartition_compatible_iff [DecidableEq V] (edges : Finset (V × V)) (p : Setoid V) :
    (∀ e ∈ edges, p e.1 e.2) ↔ diagramComponents edges ≤ p := by
  constructor
  · intro h
    exact Setoid.eqvGen_le (fun a b hab => h (a, b) hab)
  · intro h e he
    exact h (Relation.EqvGen.rel e.1 e.2 he)

/-- The partition induced on components has the same block quotient as
    the original compatible partition of slots. -/
def diagramCoarsening_blockEquiv (g : Setoid V) (p : { r : Setoid V // g ≤ r }) :
    Quotient (Setoid.correspondence g p) ≃ Quotient p.1 := by
  refine (Quotient.congrRight ?_).trans (Setoid.quotientQuotientEquivQuotient g p.1 p.2)
  intro u v
  refine Quotient.inductionOn₂ u v (fun x y => ?_)
  change p.1 x y ↔ Quotient.mk p.1 x = Quotient.mk p.1 y
  exact Quotient.eq.symm

end Components

section PartitionInsertion

variable {V : Type*}

/-- An equivalence class label for a partition after adjoining one slot.
    `none` as the new label creates its own block; choosing an old label
    attaches the new slot to the existing block with that label. -/
def diagramAdjoinLabel (p : Setoid V) (b : Option (Quotient p)) : Option V → Option (Quotient p)
  | none => b
  | some x => some (Quotient.mk p x)

/-- The partition obtained by adding a distinguished slot to an existing
    partition. -/
def diagramAdjoinPartition (p : Setoid V) (b : Option (Quotient p)) : Setoid (Option V) :=
  Setoid.ker (diagramAdjoinLabel p b)

@[simp] theorem diagramAdjoinPartition_restrict (p : Setoid V) (b : Option (Quotient p)) :
    Setoid.comap some (diagramAdjoinPartition p b) = p := by
  ext x y
  change some (Quotient.mk p x) = some (Quotient.mk p y) ↔ p x y
  rw [Option.some_inj, Quotient.eq]

/-- Adding the new slot is a bijection on actual set partitions. Its label
    is determined by the old slots in the new slot's block, if any. -/
noncomputable def diagramAdjoinPartition_equiv :
    (Σ p : Setoid V, Option (Quotient p)) ≃ Setoid (Option V) := by
  classical
  refine Equiv.ofBijective (fun p => diagramAdjoinPartition p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨p, b⟩ ⟨q, c⟩ h
    have hpq : p = q := by
      simpa only [diagramAdjoinPartition_restrict] using congrArg (Setoid.comap (some : V → Option V)) h
    subst q
    have he (x : V) : b = some (Quotient.mk p x) ↔ c = some (Quotient.mk p x) :=
      Setoid.ext_iff.mp h none (some x)
    cases b with
    | none =>
      cases c with
      | none => rfl
      | some c =>
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c
        have hbad := (he x).mpr rfl
        cases hbad
    | some b =>
      obtain ⟨x, rfl⟩ := Quotient.exists_rep b
      have hc := (he x).mp rfl
      subst c
      rfl
  · intro p
    let r := Setoid.comap (some : V → Option V) p
    by_cases h : ∃ x : V, p none (some x)
    · obtain ⟨x, hx⟩ := h
      refine ⟨⟨r, some (Quotient.mk r x)⟩, ?_⟩
      ext a b
      cases a with
      | none =>
        cases b with
        | none => exact ⟨fun _ => p.refl' _, fun _ => rfl⟩
        | some b =>
          change some (Quotient.mk r x) = some (Quotient.mk r b) ↔ p none (some b)
          rw [Option.some_inj, Quotient.eq]
          exact ⟨fun h => p.trans' hx h, fun h => p.trans' (p.symm' hx) h⟩
      | some a =>
        cases b with
        | none =>
          change some (Quotient.mk r a) = some (Quotient.mk r x) ↔ p (some a) none
          rw [Option.some_inj, Quotient.eq]
          exact ⟨fun h => p.trans' h (p.symm' hx), fun h => p.trans' h hx⟩
        | some b =>
          change some (Quotient.mk r a) = some (Quotient.mk r b) ↔ p (some a) (some b)
          rw [Option.some_inj, Quotient.eq]
          rfl
    · refine ⟨⟨r, none⟩, ?_⟩
      ext a b
      cases a with
      | none =>
        cases b with
        | none => exact ⟨fun _ => p.refl' _, fun _ => rfl⟩
        | some b =>
          change none = some (Quotient.mk r b) ↔ p none (some b)
          constructor
          · intro hbad; cases hbad
          · intro hb; exact (h ⟨b, hb⟩).elim
      | some a =>
        cases b with
        | none =>
          change some (Quotient.mk r a) = none ↔ p (some a) none
          constructor
          · intro hbad; cases hbad
          · intro ha; exact (h ⟨a, p.symm' ha⟩).elim
        | some b =>
          change some (Quotient.mk r a) = some (Quotient.mk r b) ↔ p (some a) (some b)
          rw [Option.some_inj, Quotient.eq]
          rfl

/-- The singleton extension introduces one additional block. -/
theorem diagramAdjoinPartition_card_none [Finite V] (p : Setoid V) :
    Nat.card (Quotient (diagramAdjoinPartition p none)) = Nat.card (Quotient p) + 1 := by
  have h : Function.Surjective (diagramAdjoinLabel p none) := by
    intro b
    cases b with
    | none => exact ⟨none, rfl⟩
    | some b =>
      obtain ⟨x, rfl⟩ := Quotient.exists_rep b
      exact ⟨some x, rfl⟩
  exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ h)).trans Finite.card_option

/-- Joining an existing block leaves the block count unchanged. -/
theorem diagramAdjoinPartition_card_some (p : Setoid V) (q : Quotient p) :
    Nat.card (Quotient (diagramAdjoinPartition p (some q))) = Nat.card (Quotient p) := by
  let f : Option V → Quotient p := fun x => x.elim q (Quotient.mk p)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨some x, rfl⟩
  have hr (a b : Option V) : diagramAdjoinPartition p (some q) a b ↔ Setoid.ker f a b := by
    cases a <;> cases b <;> simp [diagramAdjoinPartition, diagramAdjoinLabel, Setoid.ker,
      Function.onFun, f]
  exact Nat.card_congr ((Quotient.congrRight hr).trans (Setoid.quotientKerEquivOfSurjective f hs))

end PartitionInsertion

section PartitionCancellation

variable {V U : Type*}

/-- Relabeling the vertices induces an equivalence of their partitions. -/
def diagramPartitionEquiv (e : V ≃ U) : Setoid V ≃ Setoid U where
  toFun := Setoid.comap e.symm
  invFun := Setoid.comap e
  left_inv p := by ext x y; simp [Setoid.comap_rel]
  right_inv p := by ext x y; simp [Setoid.comap_rel]

theorem diagramPartitionEquiv_card (e : V ≃ U) (p : Setoid V) :
    Nat.card (Quotient (diagramPartitionEquiv e p)) = Nat.card (Quotient p) := by
  refine (Nat.card_congr (Quotient.congr e ?_)).symm
  intro x y
  simp [diagramPartitionEquiv, Setoid.comap_rel]

noncomputable def diagramPartitionsFintype (V : Type*) [Finite V] : Fintype (Setoid V) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  refine Fintype.ofInjective (fun p : Setoid V => (fun x y : V => decide (p x y))) ?_
  intro a b h
  ext x y
  have hxy := congrFun (congrFun h x) y
  constructor
  · intro hx
    exact of_decide_eq_true (hxy.symm.trans (decide_eq_true hx))
  · intro hx
    exact of_decide_eq_true (hxy.trans (decide_eq_true hx))

noncomputable local instance diagramPartitionsFiniteType [Finite V] : Fintype (Setoid V) :=
  diagramPartitionsFintype V

noncomputable local instance diagramBlocksFiniteType [Finite V] (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

noncomputable local instance diagramOptionFinite [Finite V] : Finite (Option V) := by
  letI : Fintype V := Fintype.ofFinite V
  exact Finite.of_fintype _

/-- The sign and factorial contributed by an actual nonempty partition in
    the moment-cumulant formula. -/
noncomputable def diagramPartitionWeight (p : Setoid V) : ℤ :=
  uvPartitionWeight (Nat.card (Quotient p) - 1)

/-- Sum of the moment-cumulant coefficient over the actual set partitions. -/
noncomputable def diagramPartitionMobiusSum (V : Type*) [Finite V] : ℤ :=
  ∑ p : Setoid V, diagramPartitionWeight p

theorem diagramPartitionMobiusSum_equiv [Finite V] [Finite U] (e : V ≃ U) :
    diagramPartitionMobiusSum V = diagramPartitionMobiusSum U := by
  unfold diagramPartitionMobiusSum
  exact Fintype.sum_equiv (diagramPartitionEquiv e) _ _ (fun p => by
    rw [diagramPartitionWeight, diagramPartitionWeight, diagramPartitionEquiv_card])

/-- The two types of extensions of a fixed old partition cancel by their
    signed factorial weights. Joining an old block has one choice per old
    block, while the singleton extension raises the block count by one. -/
theorem diagramAdjoinPartition_sum_zero [Finite V] [Nonempty V] (p : Setoid V) :
    (∑ b : Option (Quotient p), diagramPartitionWeight (diagramAdjoinPartition p b)) = 0 := by
  letI : Nonempty (Quotient p) := ⟨Quotient.mk p (Classical.choice ‹Nonempty V›)⟩
  rw [Fintype.sum_option]
  simp only [diagramPartitionWeight, diagramAdjoinPartition_card_none,
    diagramAdjoinPartition_card_some, Nat.add_sub_cancel, Finset.sum_const, nsmul_eq_mul,
    card_univ, ← Nat.card_eq_fintype_card]
  let k := Nat.card (Quotient p) - 1
  have hc : Nat.card (Quotient p) = k + 1 := by
    have hPos : 0 < Nat.card (Quotient p) := Finite.card_pos
    dsimp [k]
    omega
  rw [hc, uvPartitionWeight_succ, Nat.add_sub_cancel]
  push_cast
  ring

theorem diagramPartitionMobiusSum_option_zero (V : Type*) [Finite V] [Nonempty V] :
    diagramPartitionMobiusSum (Option V) = 0 := by
  unfold diagramPartitionMobiusSum
  have h := Fintype.sum_equiv (diagramAdjoinPartition_equiv (V := V))
    (fun p => diagramPartitionWeight (diagramAdjoinPartition p.1 p.2)) diagramPartitionWeight
    (fun _ => rfl)
  rw [← h, Fintype.sum_sigma]
  simp only [diagramAdjoinPartition_sum_zero, Finset.sum_const_zero]

theorem diagramPartitionMobiusSum_one (V : Type*) [Finite V] [Nonempty V]
    (hV : Nat.card V = 1) : diagramPartitionMobiusSum V = 1 := by
  classical
  haveI : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hV.le
  have hOnly (p : Setoid V) : p = ⊤ := by
    ext x y
    have hxy : y = x := Subsingleton.elim _ _
    subst y
    exact ⟨fun _ => trivial, fun _ => p.refl' x⟩
  haveI : Subsingleton (Quotient (⊤ : Setoid V)) :=
    ⟨fun x y => Quotient.inductionOn₂ x y (fun _ _ => Quotient.sound trivial)⟩
  haveI : Nonempty (Quotient (⊤ : Setoid V)) :=
    ⟨Quotient.mk ⊤ (Classical.choice ‹Nonempty V›)⟩
  have hQuot : Nat.card (Quotient (⊤ : Setoid V)) = 1 := by
    exact le_antisymm (Finite.card_le_one_iff_subsingleton.mpr inferInstance)
      (Nat.succ_le_iff.mpr Finite.card_pos)
  unfold diagramPartitionMobiusSum
  rw [Finset.sum_eq_single (⊤ : Setoid V)]
  · rw [diagramPartitionWeight, hQuot]
    simp [uvPartitionWeight]
  · exact fun p _ hp => (hp (hOnly p)).elim
  · simp

/-- Möbius cancellation evaluated on the genuine partitions of a finite
    component space. -/
theorem diagramPartitionMobiusSum_eq (V : Type*) [Finite V] [Nonempty V] :
    diagramPartitionMobiusSum V = if Nat.card V = 1 then 1 else 0 := by
  by_cases h : Nat.card V = 1
  · simpa only [h, if_true] using diagramPartitionMobiusSum_one V h
  · rw [if_neg h]
    let k := Nat.card V - 1
    have hPos : 0 < Nat.card V := Finite.card_pos
    have hCard : Nat.card V = k + 1 := by dsimp [k]; omega
    haveI : Nonempty (Fin k) := ⟨⟨0, by dsimp [k]; omega⟩⟩
    exact (diagramPartitionMobiusSum_equiv
      ((Finite.equivFinOfCardEq hCard).trans (finSuccEquiv k))).trans
      (diagramPartitionMobiusSum_option_zero (Fin k))

variable [DecidableEq V]

/-- Restriction to components is an equivalence on precisely the
    partitions whose blocks do not split an edge. -/
def diagramCompatiblePartitions_equiv (edges : Finset (V × V)) :
    {p : Setoid V // ∀ e ∈ edges, p e.1 e.2} ≃ Setoid (Quotient (diagramComponents edges)) :=
  (show {p : Setoid V // ∀ e ∈ edges, p e.1 e.2} ≃ {p : Setoid V // diagramComponents edges ≤ p} from
    { toFun := fun p => ⟨p.1, (diagramPartition_compatible_iff edges p.1).mp p.2⟩
      invFun := fun p => ⟨p.1, (diagramPartition_compatible_iff edges p.1).mpr p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    (Setoid.correspondence (diagramComponents edges)).toEquiv

theorem diagramCompatiblePartitions_weight (edges : Finset (V × V))
    (p : {p : Setoid V // ∀ e ∈ edges, p e.1 e.2}) :
    diagramPartitionWeight (diagramCompatiblePartitions_equiv edges p) = diagramPartitionWeight p.1 := by
  let g := diagramComponents edges
  let q : {p : Setoid V // g ≤ p} := ⟨p.1, (diagramPartition_compatible_iff edges p.1).mp p.2⟩
  change diagramPartitionWeight (g.correspondence q) = diagramPartitionWeight p.1
  unfold diagramPartitionWeight
  rw [Nat.card_congr (diagramCoarsening_blockEquiv g q)]

/-- A pairing with a chosen slot has one component exactly when every slot
    is reachable from that slot through the paired edges. -/
theorem diagramComponents_card_one_iff [Finite V] (edges : Finset (V × V)) (root : V) :
    Nat.card (Quotient (diagramComponents edges)) = 1 ↔ ∀ v, UVReach edges root v := by
  constructor
  · intro h v
    have hSub : Subsingleton (Quotient (diagramComponents edges)) :=
      Finite.card_le_one_iff_subsingleton.mp h.le
    exact diagramComponents_rel_iff.mp (Quotient.exact
      (hSub.elim (Quotient.mk (diagramComponents edges) root) (Quotient.mk (diagramComponents edges) v)))
  · intro hc
    have hSub : Subsingleton (Quotient (diagramComponents edges)) := by
      constructor
      intro u v
      refine Quotient.inductionOn₂ u v (fun a b => ?_)
      exact Quotient.sound (diagramComponents_rel_iff.mpr (uvReach_trans (uvReach_symm (hc a)) (hc b)))
    haveI : Nonempty (Quotient (diagramComponents edges)) := ⟨Quotient.mk _ root⟩
    exact le_antisymm (Finite.card_le_one_iff_subsingleton.mpr hSub) (Nat.succ_le_iff.mpr Finite.card_pos)

/-- The coefficient of one Wick pairing in the moment-cumulant sum, with
    partitions required to contain each paired edge in one block. -/
noncomputable def diagramPairingCoefficient [Finite V] (edges : Finset (V × V)) : ℤ := by
  classical
  exact ∑ p : {p : Setoid V // ∀ e ∈ edges, p e.1 e.2}, diagramPartitionWeight p.1

open scoped Classical in
/-- The actual partition coefficient is one for a connected pairing and
    zero for every disconnected pairing. -/
theorem diagramPairingCoefficient_connected [Finite V] (edges : Finset (V × V)) (root : V) :
    diagramPairingCoefficient edges = if ∀ v, UVReach edges root v then 1 else 0 := by
  classical
  haveI : Nonempty (Quotient (diagramComponents edges)) := ⟨Quotient.mk _ root⟩
  calc
    _ = diagramPartitionMobiusSum (Quotient (diagramComponents edges)) := by
      unfold diagramPairingCoefficient diagramPartitionMobiusSum
      exact Fintype.sum_equiv (diagramCompatiblePartitions_equiv edges) _ _ (fun p =>
        (diagramCompatiblePartitions_weight edges p).symm)
    _ = _ := by simp only [diagramPartitionMobiusSum_eq, diagramComponents_card_one_iff edges root]

open scoped Classical in
omit [DecidableEq V] in
theorem diagramPairingCoefficient_cast_as_filter [Finite V] {R : Type*} [Ring R]
    (edges : Finset (V × V)) :
    (diagramPairingCoefficient edges : R) =
      ∑ p ∈ (univ : Finset (Setoid V)).filter (fun p => ∀ e ∈ edges, p e.1 e.2),
        (diagramPartitionWeight p : R) := by
  classical
  unfold diagramPairingCoefficient
  rw [Int.cast_sum]
  have h : (univ : Finset (Setoid V)).subtype (fun p => ∀ e ∈ edges, p e.1 e.2) = univ := by
    ext p
    simp
  rw [← Finset.sum_subtype_eq_sum_filter, h]

open scoped Classical in
/-- The finite moment-cumulant sum of compatible Wick diagrams is exactly
    the sum of the connected ones. Compatibility is imposed on every
    edge. Different diagrams can project to the same slot graph without
    being identified in this sum. -/
theorem diagramPartitionSum_connected_only {D R : Type*} [Ring R] [Finite V]
    (root : V) (diagrams : Finset D) (edges : D → Finset (V × V)) (weight : D → R) :
    (∑ p : Setoid V, (diagramPartitionWeight p : R) *
      ∑ d ∈ diagrams.filter (fun d => ∀ e ∈ edges d, p e.1 e.2), weight d) =
    ∑ d ∈ diagrams.filter (fun d => ∀ v, UVReach (edges d) root v), weight d := by
  classical
  simp only [Finset.sum_filter, mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro d hd
  conv_lhs => rw [← Finset.sum_filter, ← Finset.sum_mul]
  rw [← diagramPairingCoefficient_cast_as_filter, diagramPairingCoefficient_connected (edges d) root]
  by_cases h : ∀ v, UVReach (edges d) root v <;> simp [h]

end PartitionCancellation

section ActualWickLists

variable {I V : Type*} [LinearOrder I]

/-- The explicit disjoint enumeration corresponding to `uvRealWickSum`.
    At each step pair the least remaining position with one partner, then
    recurse on the remaining positions. -/
noncomputable def diagramWickMatchingLists (s : Finset I) : Finset (List (I × I)) :=
  if h : s.Nonempty then
    let i := s.min' h
    (s.erase i).attach.biUnion (fun j =>
      (diagramWickMatchingLists ((s.erase i).erase j.1)).image (List.cons (i, j.1)))
  else {[]}
termination_by s.card
decreasing_by exact (card_erase_lt_of_mem j.2).trans (card_erase_lt_of_mem (min'_mem _ _))

/-- The weight of one pairing is the product of the covariances of its
    ordered pairs. -/
def diagramWickListWeight (cov : I → I → ℝ) (p : List (I × I)) : ℝ :=
  (p.map (fun e => cov e.1 e.2)).prod

/-- The previously proved Wick recurrence is a sum over actual edge lists,
    with no extra multiplicity from the order of the enumeration. -/
theorem diagramWickMatchingLists_sum (cov : I → I → ℝ) (s : Finset I) :
    uvRealWickSum cov s = ∑ p ∈ diagramWickMatchingLists s, diagramWickListWeight cov p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let i := s.min' h
      have hi : i ∈ s := min'_mem s h
      rw [uvRealWickSum, dif_pos h, diagramWickMatchingLists, dif_pos h]
      dsimp only
      let family : ↥(s.erase i) → Finset (List (I × I)) := fun j =>
        (diagramWickMatchingLists ((s.erase i).erase j.1)).image (List.cons (i, j.1))
      change (∑ j ∈ (s.erase i).attach, cov i j.1 * uvRealWickSum cov ((s.erase i).erase j.1)) =
        ∑ p ∈ (s.erase i).attach.biUnion family, diagramWickListWeight cov p
      have hDisjoint : (↑(s.erase i).attach : Set ↥(s.erase i)).PairwiseDisjoint family := by
        intro x _ y _ hxy
        apply Finset.disjoint_left.mpr
        intro p hx hy
        obtain ⟨px, _, hx⟩ := Finset.mem_image.mp hx
        obtain ⟨py, _, hy⟩ := Finset.mem_image.mp hy
        have hHead : some (i, x.1) = some (i, y.1) := congrArg List.head? (hx.trans hy.symm)
        exact hxy (Subtype.ext (congrArg Prod.snd (Option.some.inj hHead)))
      rw [Finset.sum_biUnion hDisjoint]
      apply sum_congr rfl
      intro j hj
      dsimp [family]
      have hlt : (s.erase i).erase j.1 ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), ih _ hlt]
      simp only [diagramWickListWeight, List.map_cons, List.prod_cons, ← Finset.mul_sum]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [uvRealWickSum, diagramWickMatchingLists, diagramWickListWeight]

/-- Every explicit Wick matching uses two Gaussian insertion positions
    per edge and uses all available positions. -/
theorem diagramWickMatchingLists_length {s : Finset I} {p : List (I × I)}
    (hp : p ∈ diagramWickMatchingLists s) : 2 * p.length = s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let i := s.min' h
      have hi : i ∈ s := min'_mem s h
      rw [diagramWickMatchingLists, dif_pos h] at hp
      dsimp only at hp
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨rest, hRest, rfl⟩ := Finset.mem_image.mp hj
      have hLt : (s.erase i).erase j.1 ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
      have hLen := ih _ hLt hRest
      rw [card_erase_of_mem j.2, card_erase_of_mem hi] at hLen
      have hCard : 1 < s.card := by
        have hji := card_pos.mpr ⟨j.1, j.2⟩
        rw [card_erase_of_mem hi] at hji
        omega
      simp only [List.length_cons]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h] at hp ⊢
      simp [diagramWickMatchingLists] at hp
      simp [hp]

/-- The double factorial counts the actual Wick matching lists, not only
    the abstract insertion histories. -/
theorem diagramWickMatchingLists_card_even (s : Finset I) (n : ℕ) (h : s.card = 2 * n) :
    (diagramWickMatchingLists s).card = uvPairingCount n := by
  have hw := diagramWickMatchingLists_sum (fun _ _ : I => (1 : ℝ)) s
  rw [diagram_constantWick_even _ n s h, one_pow, mul_one] at hw
  have hOne (p : List (I × I)) : diagramWickListWeight (fun _ _ => (1 : ℝ)) p = 1 := by
    induction p with
    | nil => rfl
    | cons a p ih => simp only [diagramWickListWeight, List.map_cons, List.prod_cons, one_mul] at ih ⊢; exact ih
  simp only [hOne, Finset.sum_const, nsmul_eq_mul, mul_one] at hw
  exact_mod_cast hw.symm

variable [DecidableEq V]

noncomputable local instance diagramActualPartitionsFiniteType [Finite V] : Fintype (Setoid V) :=
  diagramPartitionsFintype V

noncomputable local instance diagramActualBlocksFiniteType [Finite V] (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- The same Wick matching projected from insertion positions to chains.
    Duplicate projected edges have no effect on connectivity. The original
    list still determines the weight and multiplicity. -/
def diagramWickProjectedEdges (slot : I → V) (pairs : List (I × I)) : Finset (V × V) :=
  (pairs.map (fun e => (slot e.1, slot e.2))).toFinset

omit [LinearOrder I] in
theorem diagramWickProjection_compatible (slot : I → V) (pairs : List (I × I)) (p : Setoid V) :
    (∀ e ∈ diagramWickProjectedEdges slot pairs, p e.1 e.2) ↔
      ∀ e ∈ pairs, p (slot e.1) (slot e.2) := by
  constructor
  · intro h e he
    exact h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
  · intro h e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact h d hd

/-- A connected Wick matching requires at least `2k-2` actual Gaussian
    insertion positions, where `k` is the number of chain slots. -/
theorem diagramConnectedWickMatching_minimum [Fintype V] (root : V) (slot : I → V)
    {s : Finset I} {p : List (I × I)} (hp : p ∈ diagramWickMatchingLists s)
    (hConn : ∀ v, UVReach (diagramWickProjectedEdges slot p) root v) :
    2 * Fintype.card V - 2 ≤ s.card := by
  obtain ⟨T, _, hT, hCard⟩ := uvConnected_spanningGrowth hConn
  have hCardT := card_le_card hT
  have hBound : (diagramWickProjectedEdges slot p).card ≤ p.length := by
    unfold diagramWickProjectedEdges
    simpa only [List.length_map] using (List.toFinset_card_le (p.map (fun e => (slot e.1, slot e.2))))
  have hLen := diagramWickMatchingLists_length hp
  omega

open scoped Classical in
omit [LinearOrder I] in
private theorem diagramWickListWeight_mask (p : Setoid V) (slot : I → V)
    (cov : I → I → ℝ) (pairs : List (I × I)) :
    diagramWickListWeight (fun i j => if p (slot i) (slot j) then cov i j else 0) pairs =
      if ∀ e ∈ diagramWickProjectedEdges slot pairs, p e.1 e.2 then diagramWickListWeight cov pairs else 0 := by
  classical
  by_cases h : ∀ e ∈ diagramWickProjectedEdges slot pairs, p e.1 e.2
  · rw [if_pos h]
    unfold diagramWickListWeight
    congr 1
    apply List.map_congr_left
    intro e he
    dsimp only
    rw [if_pos ((diagramWickProjection_compatible slot pairs p).mp h e he)]
  · rw [if_neg h]
    unfold diagramWickListWeight
    have h' : ¬ ∀ e ∈ pairs, p (slot e.1) (slot e.2) :=
      fun h' => h ((diagramWickProjection_compatible slot pairs p).mpr h')
    push_neg at h'
    obtain ⟨e, he, hp⟩ := h'
    exact List.prod_eq_zero (List.mem_map.mpr ⟨e, he, if_neg hp⟩)

open scoped Classical in
/-- A partition sets the covariance between different blocks to zero.
    This removes precisely the Wick lists with an incompatible edge. -/
theorem diagramWickMasked_sum (p : Setoid V) (slot : I → V) (cov : I → I → ℝ) (s : Finset I) :
    uvRealWickSum (fun i j => if p (slot i) (slot j) then cov i j else 0) s =
      ∑ pairs ∈ (diagramWickMatchingLists s).filter
        (fun pairs => ∀ e ∈ diagramWickProjectedEdges slot pairs, p e.1 e.2),
        diagramWickListWeight cov pairs := by
  rw [diagramWickMatchingLists_sum, Finset.sum_filter]
  exact sum_congr rfl (fun pairs _ => diagramWickListWeight_mask p slot cov pairs)

open scoped Classical in
/-- The signed sum of actual Wick expressions with covariance zero across
    partition blocks contains exactly the matchings that connect the slots. -/
theorem diagramMaskedWick_sum_connected [Finite V] (root : V) (slot : I → V)
    (cov : I → I → ℝ) (s : Finset I) :
    (∑ p : Setoid V, (diagramPartitionWeight p : ℝ) *
      uvRealWickSum (fun i j => if p (slot i) (slot j) then cov i j else 0) s) =
    ∑ pairs ∈ (diagramWickMatchingLists s).filter
      (fun pairs => ∀ v, UVReach (diagramWickProjectedEdges slot pairs) root v),
      diagramWickListWeight cov pairs := by
  simp_rw [diagramWickMasked_sum]
  exact diagramPartitionSum_connected_only root (diagramWickMatchingLists s)
    (diagramWickProjectedEdges slot) (diagramWickListWeight cov)

open scoped Classical in
/-- The Wick expression with covariance zero between labels factors into
    the Wick expressions for the label fibers. This follows directly by
    exposing the least remaining position and its same-label partners. -/
theorem diagramWick_factor_labels {J : Type*} [DecidableEq J] (tag : I → J)
    (cov : I → I → ℝ) (s : Finset I) (parts : Finset J)
    (hCover : ∀ i ∈ s, tag i ∈ parts) :
    uvRealWickSum (fun i j => if tag i = tag j then cov i j else 0) s =
      ∏ b ∈ parts, uvRealWickSum cov (s.filter (fun i => tag i = b)) := by
  classical
  let masked : I → I → ℝ := fun i j => if tag i = tag j then cov i j else 0
  change uvRealWickSum masked s = _
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let i := s.min' h
      let a := tag i
      let sa := s.filter (fun u => tag u = a)
      let rest := ∏ b ∈ parts.erase a, uvRealWickSum cov (s.filter (fun i => tag i = b))
      have hi : i ∈ s := min'_mem s h
      have ha : a ∈ parts := hCover i hi
      have hia : i ∈ sa := mem_filter.mpr ⟨hi, rfl⟩
      have hsa : sa.Nonempty := ⟨i, hia⟩
      have hmin : sa.min' hsa = i := le_antisymm (min'_le _ _ hia)
        (min'_le _ _ (mem_filter.mp (min'_mem _ _)).1)
      have hFilt : (s.erase i).filter (fun u => tag u = a) = sa.erase i := by
        ext u
        simp only [sa, mem_filter, mem_erase]
        tauto
      have hStep (j : I) (hj : j ∈ sa.erase i) :
          uvRealWickSum masked ((s.erase i).erase j) = uvRealWickSum cov ((sa.erase i).erase j) * rest := by
        have hja : tag j = a := (mem_filter.mp (mem_of_mem_erase hj)).2
        have hLt : (s.erase i).erase j ⊂ s :=
          Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
        rw [ih _ hLt (fun k hk => hCover k (mem_of_mem_erase (mem_of_mem_erase hk)))]
        rw [← Finset.prod_erase_mul parts _ ha]
        have hSame : ((s.erase i).erase j).filter (fun k => tag k = a) = (sa.erase i).erase j := by
          ext k
          simp only [sa, mem_filter, mem_erase]
          tauto
        have hOther (b : J) (hb : b ∈ parts.erase a) :
            ((s.erase i).erase j).filter (fun k => tag k = b) = s.filter (fun k => tag k = b) := by
          have hba := (mem_erase.mp hb).1
          ext k
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨_, _, hk⟩, hkb⟩
            exact ⟨hk, hkb⟩
          · rintro ⟨hk, hkb⟩
            have hki : k ≠ i := fun e => hba (hkb.symm.trans (congrArg tag e))
            have hkj : k ≠ j := fun e => hba (hkb.symm.trans ((congrArg tag e).trans hja))
            exact ⟨⟨hkj, hki, hk⟩, hkb⟩
        have hProd : (∏ b ∈ parts.erase a, uvRealWickSum cov (((s.erase i).erase j).filter (fun k => tag k = b))) = rest :=
          Finset.prod_congr rfl fun b hb => congrArg (uvRealWickSum cov) (hOther b hb)
        rw [hSame, hProd, mul_comm]
      have hWick : uvRealWickSum masked s =
          ∑ j ∈ sa.erase i, cov i j * uvRealWickSum masked ((s.erase i).erase j) := by
        rw [uvRealWickSum, dif_pos h]
        dsimp only
        rw [Finset.sum_attach (s.erase i) (fun j => masked i j * uvRealWickSum masked ((s.erase i).erase j)),
          ← hFilt, Finset.sum_filter]
        apply sum_congr rfl
        intro j hj
        by_cases hjTag : tag j = a
        · simp [masked, a, hjTag]
        · simp [masked, a, hjTag, Ne.symm]
      have hWickBlock : uvRealWickSum cov sa =
          ∑ j ∈ sa.erase i, cov i j * uvRealWickSum cov ((sa.erase i).erase j) := by
        rw [uvRealWickSum, dif_pos hsa]
        dsimp only
        rw [hmin, Finset.sum_attach (sa.erase i) (fun j => cov i j * uvRealWickSum cov ((sa.erase i).erase j))]
      calc
        _ = ∑ j ∈ sa.erase i, cov i j * uvRealWickSum masked ((s.erase i).erase j) := hWick
        _ = (∑ j ∈ sa.erase i, cov i j * uvRealWickSum cov ((sa.erase i).erase j)) * rest := by
          rw [Finset.sum_mul]
          exact sum_congr rfl (fun j hj => by rw [hStep j hj, mul_assoc])
        _ = _ := by
          rw [← hWickBlock, ← Finset.prod_erase_mul parts _ ha]
          exact mul_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [uvRealWickSum]

open scoped Classical in
omit [DecidableEq V] in
/-- The actual product of Wick moments over the blocks relevant to one
    slot partition is the Wick moment with covariance masked across blocks. -/
theorem diagramWick_partition_product [Finite V] (p : Setoid V) (slot : I → V)
    (cov : I → I → ℝ) (s : Finset I) :
    (∏ b : Quotient p, uvRealWickSum cov (s.filter (fun i => Quotient.mk p (slot i) = b))) =
      uvRealWickSum (fun i j => if p (slot i) (slot j) then cov i j else 0) s := by
  have h := (diagramWick_factor_labels (fun i => Quotient.mk p (slot i)) cov s univ
    (fun _ _ => mem_univ _)).symm
  simpa only [Quotient.eq] using h

open scoped Classical in
/-- The actual moment-cumulant combination of the individual Wick moments
    retains exactly the pairings that connect the chain slots. The test
    indices in `s` range over Gaussian insertion positions. -/
theorem diagramWick_cumulant_connected_only [Finite V] (root : V) (slot : I → V)
    (cov : I → I → ℝ) (s : Finset I) :
    (∑ p : Setoid V, (diagramPartitionWeight p : ℝ) *
      ∏ b : Quotient p, uvRealWickSum cov (s.filter (fun i => Quotient.mk p (slot i) = b))) =
    ∑ pairs ∈ (diagramWickMatchingLists s).filter
      (fun pairs => ∀ v, UVReach (diagramWickProjectedEdges slot pairs) root v),
      diagramWickListWeight cov pairs := by
  simp_rw [diagramWick_partition_product]
  exact diagramMaskedWick_sum_connected root slot cov s

open scoped Classical in
/-- The cumulant of actual products of white-noise evaluations in the
    chain slots equals the sum over their connected Wick diagrams. -/
theorem diagramWhiteNoise_chainCumulant_connected {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {ν : Measure X} {P : Measure Ω}
    {K : Type} [Fintype K] [LinearOrder K] [Finite V]
    (W : WhiteNoiseLaw ν P) (root : V) (slots : Finset V) (hSlots : ∀ v, v ∈ slots)
    (slot : K → V) (f : K → Lp ℝ 2 ν) (s : Finset K) :
    (∑ p : Setoid V, (diagramPartitionWeight p : ℝ) *
      ∏ b : Quotient p, ∫ ω,
        ∏ v ∈ slots.filter (fun v => Quotient.mk p v = b),
          ∏ i ∈ s.filter (fun i => slot i = v), W.evaluate (f i) ω ∂P) =
    ∑ pairs ∈ (diagramWickMatchingLists s).filter
      (fun pairs => ∀ v, UVReach (diagramWickProjectedEdges slot pairs) root v),
      diagramWickListWeight (fun i j => @inner ℝ _ _ (f i) (f j)) pairs := by
  have hBlock (p : Setoid V) (b : Quotient p) :
      (∫ ω, ∏ v ∈ slots.filter (fun v => Quotient.mk p v = b),
        ∏ i ∈ s.filter (fun i => slot i = v), W.evaluate (f i) ω ∂P) =
      uvRealWickSum (fun i j => @inner ℝ _ _ (f i) (f j))
        (s.filter (fun i => Quotient.mk p (slot i) = b)) := by
    calc
      _ = ∫ ω, ∏ i ∈ s.filter (fun i => Quotient.mk p (slot i) = b), W.evaluate (f i) ω ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          have h := Finset.prod_fiberwise_eq_prod_filter s
            (slots.filter (fun v => Quotient.mk p v = b)) slot
            (fun i => W.evaluate (f i) ω)
          simpa only [Finset.mem_filter, hSlots, true_and] using h
      _ = _ := W.integral_Wick f _
  simp_rw [hBlock]
  exact diagramWick_cumulant_connected_only root slot (fun i j => @inner ℝ _ _ (f i) (f j)) s

open scoped Classical in
/-- The ring-linear connected-diagram identity with the actual Haar
    covariance of periodized mollifier tests. -/
theorem diagramMollifiedNoise_chainCumulant_connected {L B : ℝ} [Fact (0 < L)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : Type}
    [Fintype K] [LinearOrder K] [Finite V]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    (root : V) (slots : Finset V) (hSlots : ∀ v, v ∈ slots)
    (slot : K → V) (x : K → PAMTorus L) (s : Finset K) :
    (∑ p : Setoid V, (diagramPartitionWeight p : ℝ) *
      ∏ b : Quotient p, ∫ ω,
        ∏ v ∈ slots.filter (fun v => Quotient.mk p v = b),
          ∏ i ∈ s.filter (fun i => slot i = v), W.evaluate (mollifierNoiseTest hφ hB (x i)) ω ∂P) =
    ∑ pairs ∈ (diagramWickMatchingLists s).filter
      (fun pairs => ∀ v, UVReach (diagramWickProjectedEdges slot pairs) root v),
      diagramWickListWeight (fun i j => ∫ y, φ (x i - y) * φ (x j - y)) pairs := by
  have h := diagramWhiteNoise_chainCumulant_connected W root slots hSlots slot
    (fun i => mollifierNoiseTest hφ hB (x i)) s
  simp_rw [mollifierNoiseTest_inner] at h
  exact h

end ActualWickLists

end PAM4D
