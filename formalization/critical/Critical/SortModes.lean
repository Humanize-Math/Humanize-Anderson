import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable sorting of the absolute eigenvalues

For a nondecreasing enumeration tending to +∞, only the finite part
before a value at least |f 0| can need reordering. Enumerate the finite
permutations once. The test that a fixed candidate works involves
countably many measurable comparisons, including in the case of ties.
-/
noncomputable section
namespace Critical.Modes
open Filter MeasureTheory

private abbrev Candidate := Σ n : ℕ, Equiv.Perm (Fin n)

private def initial (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

private def extend (c : Candidate) : Equiv.Perm ℕ := c.2.viaEmbedding (initial c.1)

private theorem before {n i : ℕ} (p : Equiv.Perm (Fin n)) (hi : i < n) :
    extend ⟨n,p⟩ i = (p ⟨i,hi⟩).val :=
  p.viaEmbedding_apply (initial n) ⟨i,hi⟩

private theorem after (c : Candidate) {j : ℕ} (hj : c.1 ≤ j) :
    extend c j = j := by
  apply Equiv.Perm.viaEmbedding_apply_of_not_mem
  rintro ⟨i,hi⟩
  change i.val = j at hi
  subst j
  exact not_lt_of_ge hj i.isLt

private theorem order_prefix {n : ℕ} (g : Fin n → ℝ) :
    ∃ p : Equiv.Perm (Fin n), Monotone (g ∘ p) := by
  let F (i : Fin n) : ℝ ×ₗ Fin n := toLex (g i,i)
  have hF : Function.Injective F := fun _ _ h => congrArg (fun z => (ofLex z).2) h
  let E := Equiv.ofInjective F hF
  letI : Fintype (Set.range F) := Fintype.ofEquiv _ E
  have hc : Fintype.card (Set.range F) = n :=
    (Fintype.card_congr E.symm).trans (Fintype.card_fin _)
  let S := Fintype.orderIsoFinOfCardEq (Set.range F) hc
  refine ⟨S.toEquiv.trans E.symm,?_⟩
  intro i j hij
  have h : E (E.symm (S i)) ≤ E (E.symm (S j)) := by
    rw [E.apply_symm_apply,E.apply_symm_apply]
    exact S.monotone hij
  exact Prod.Lex.monotone_fst (F (E.symm (S i))) (F (E.symm (S j))) h

private theorem exists_order (f : ℕ → ℝ) (ho : Monotone f) (ht : Tendsto f atTop atTop) :
    ∃ c : Candidate, Monotone (fun j => |f (extend c j)|) := by
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_ge_atTop |f 0|)).exists
  let g (i : Fin n) := |f i.val|
  obtain ⟨p,hp⟩ := order_prefix g
  refine ⟨⟨n,p⟩,?_⟩
  intro i j hij
  change |f (extend ⟨n,p⟩ i)| ≤ |f (extend ⟨n,p⟩ j)|
  by_cases hj : j < n
  · have hi := lt_of_le_of_lt hij hj
    rw [before p hi,before p hj]
    exact hp (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)
  · have hnj := le_of_not_gt hj
    have hu := hn.trans (ho hnj)
    rw [after ⟨n,p⟩ hnj,abs_of_nonneg ((abs_nonneg _).trans hu)]
    apply abs_le.mpr
    refine ⟨(neg_le_neg hu).trans ((neg_abs_le _).trans (ho (Nat.zero_le _))),?_⟩
    by_cases hi : i < n
    · rw [before p hi]
      exact ho ((p ⟨i,hi⟩).isLt.le.trans hnj)
    · rw [after ⟨n,p⟩ (le_of_not_gt hi)]
      exact ho hij

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem sorted_measurable (f : Ω → ℕ → ℝ) (hm : ∀ i, Measurable (fun ω => f ω i))
    (p : Equiv.Perm ℕ) :
    MeasurableSet {ω | Monotone (fun j => |f ω (p j)|)} := by
  have he : {ω | Monotone (fun j => |f ω (p j)|)} =
      ⋂ j, {ω | |f ω (p j)| ≤ |f ω (p (j+1))|} := by
    ext ω
    rw [Set.mem_setOf,Set.mem_iInter]
    exact ⟨fun h j => h (Nat.le_succ j),fun h => monotone_nat_of_le_succ h⟩
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (continuous_abs.measurable.comp (hm (p j))) (continuous_abs.measurable.comp (hm (p (j+1))))

/-- Both the ordering by absolute value and preservation of the tail
hold separately at each sample. No deterministic cutoff is required. -/
theorem measurable_sort_finite (f : Ω → ℕ → ℝ) (hm : ∀ i, Measurable (fun ω => f ω i))
    (ho : ∀ ω, Monotone (f ω)) (ht : ∀ ω, Tendsto (f ω) atTop atTop) :
    ∃ p : Ω → Equiv.Perm ℕ, (∀ j, Measurable (fun ω => p ω j)) ∧
      ∀ ω, Monotone (fun j => |f ω (p ω j)|) ∧ ∀ᶠ j in atTop, p ω j = j := by
  classical
  letI : Nonempty Candidate := ⟨⟨0,Equiv.refl _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat Candidate
  let P (ω : Ω) (n : ℕ) := Monotone (fun j => |f ω (extend (e n) j)|)
  have hp (ω) : ∃ n, P ω n := by
    obtain ⟨c,hc⟩ := exists_order (f ω) (ho ω) (ht ω)
    obtain ⟨n,rfl⟩ := he c
    exact ⟨n,hc⟩
  have hN : Measurable (fun ω => Nat.find (hp ω)) :=
    measurable_find hp (fun n => sorted_measurable f hm (extend (e n)))
  refine ⟨fun ω => extend (e (Nat.find (hp ω))),?_,?_⟩
  · intro j
    exact (measurable_of_countable (fun n => extend (e n) j)).comp hN
  · intro ω
    refine ⟨Nat.find_spec (hp ω),?_⟩
    exact (eventually_ge_atTop (e (Nat.find (hp ω))).1).mono fun _ hj => after _ hj

theorem measurable_sort (f : Ω → ℕ → ℝ) (hm : ∀ i, Measurable (fun ω => f ω i))
    (ho : ∀ ω, Monotone (f ω)) (ht : ∀ ω, Tendsto (f ω) atTop atTop) :
    ∃ p : Ω → Equiv.Perm ℕ, (∀ j, Measurable (fun ω => p ω j)) ∧
      ∀ ω, Monotone (fun j => |f ω (p ω j)|) := by
  obtain ⟨p,hp,hs⟩ := measurable_sort_finite f hm ho ht
  exact ⟨p,hp,fun ω => (hs ω).1⟩

end Critical.Modes

