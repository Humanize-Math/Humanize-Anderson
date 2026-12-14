import FixedMass.PhysicalMarkedMixedRemainderSplit

/-! The two-slot split has only the empty and the full surviving
set. This fixes the four nonleading binary terms. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance (priority := 2000) markedSplitGeometryDecEq : DecidableEq (Fin 2) := Classical.decEq _

theorem hierarchyRemaining_finTwo_eq_singleton (i : Fin 2) :
    hierarchyRemaining i = ({1-i} : Finset (Fin 2)) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [hierarchyRemaining]

theorem markedMixedSlot_eq_zero_or_one (i : Fin 2) : i=0 ∨ i=1 := by
  fin_cases i <;> simp

def markedMixedEmptySplit (i : Fin 2) : (hierarchyRemaining i).powerset :=
  ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

def markedMixedFullSplit (i : Fin 2) : (hierarchyRemaining i).powerset :=
  ⟨hierarchyRemaining i,Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩

theorem markedMixedSplit_empty_or_full (i : Fin 2) (S : (hierarchyRemaining i).powerset) :
    S = markedMixedEmptySplit i ∨ S = markedMixedFullSplit i := by
  have hS : S.1 ⊆ hierarchyRemaining i := Finset.mem_powerset.mp S.2
  have hS' : S.1 ⊆ ({1-i} : Finset (Fin 2)) := fun _ hz => by
    simpa only [hierarchyRemaining_finTwo_eq_singleton] using hS hz
  rcases Finset.subset_singleton_iff.mp hS' with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (h.trans (hierarchyRemaining_finTwo_eq_singleton i).symm))

theorem markedMixedSplit_full_ne_empty (i : Fin 2) :
    markedMixedFullSplit i ≠ markedMixedEmptySplit i := by
  intro h
  have hS : hierarchyRemaining i = ∅ := congrArg Subtype.val h
  rw [hierarchyRemaining_finTwo_eq_singleton] at hS
  exact (Finset.not_mem_empty (1-i) (hS ▸ Finset.mem_singleton_self _)).elim

theorem markedMixedSplit_attach_eq_pair (i : Fin 2) :
    (hierarchyRemaining i).powerset.attach = {markedMixedEmptySplit i,markedMixedFullSplit i} := by
  ext z
  simp only [Finset.mem_attach,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact markedMixedSplit_empty_or_full i z

theorem markedMixedSplit_attach_erase_empty (i : Fin 2) :
    (hierarchyRemaining i).powerset.attach.erase (markedMixedEmptySplit i) = {markedMixedFullSplit i} := by
  rw [markedMixedSplit_attach_eq_pair]
  exact Finset.erase_insert (by simpa only [Finset.mem_singleton] using (markedMixedSplit_full_ne_empty i).symm)

theorem markedMixedSplit_attach_erase_full (i : Fin 2) :
    (hierarchyRemaining i).powerset.attach.erase (markedMixedFullSplit i) = {markedMixedEmptySplit i} := by
  rw [markedMixedSplit_attach_eq_pair,Finset.pair_comm]
  exact Finset.erase_insert (by simpa only [Finset.mem_singleton] using markedMixedSplit_full_ne_empty i)

end FixedMass
