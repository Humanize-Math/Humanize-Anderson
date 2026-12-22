import Critical.RollingInclusive

/-! A canonical observation on the pre-insertion face. It works
without a nonvanishing last step and agrees for different choices
of terminal length. -/
noncomputable section
namespace Critical.Seed.Mesh
open Set
set_option maxHeartbeats 260000

variable {β N M τ τ' x : ℝ} {a : Setup β}
    (r : Mesh a N τ) (p : Mesh a M τ') {j : ℕ}

private theorem found (x : ℝ) : ∃ j, j = r.k ∨ x ≤ r.logPoint (j+1) :=
  ⟨r.k,Or.inl rfl⟩

open Classical in
def firstFace (x : ℝ) := Nat.find (r.found x)

open Classical in
theorem first_le (hx : x ≤ r.logPoint (j+1)) : r.firstFace x ≤ j :=
  Nat.find_min' (r.found x) (.inr hx)

theorem first_spec (hx : r.logPoint 0 ≤ x) (hu : x ≤ r.logPoint r.k) :
    r.firstFace x ≤ r.k ∧ x ∈ r.arc (r.firstFace x) := by
  classical
  have he : r.firstFace x = r.k ∨ x ≤ r.logPoint (r.firstFace x+1) :=
    Nat.find_spec (r.found x)
  refine ⟨Nat.find_min' (r.found x) (.inl rfl),?_,?_⟩
  · rcases Nat.eq_zero_or_pos (r.firstFace x) with h|h
    · rwa [h]
    apply le_of_not_ge
    intro hh
    have hg : x ≤ r.logPoint (r.firstFace x-1+1) := by rwa [Nat.sub_add_cancel h]
    exact (not_le.mpr (Nat.sub_lt h Nat.zero_lt_one)) (r.first_le hg)
  exact he.elim (fun h => hu.trans (r.logPoint_mono (by omega))) id

theorem first_match (he : τ = τ') (hx : r.logPoint 0 ≤ x)
    (hu : x ≤ r.logPoint r.k) (hv : x ≤ p.logPoint p.k) :
    r.firstFace x = p.firstFace x ∧ ∀ l ≤ r.firstFace x, r.t l = p.t l := by
  subst τ'
  have hy : p.logPoint 0 ≤ x := by simpa [logPoint,r.start,p.start] using hx
  obtain ⟨hr,ht⟩ := r.first_spec hx hu
  obtain ⟨hp,hs⟩ := p.first_spec hy hv
  obtain ⟨i,hi,_,ha,hb,hc⟩ := r.aligned p hr ht hv
  obtain ⟨j,hj,_,_,_,hd⟩ := p.aligned r hp hs hu
  have heq : r.firstFace x = i := le_antisymm (r.first_le hb.2) hi
  exact ⟨le_antisymm ((r.first_le hd.2).trans hj) ((p.first_le hc.2).trans hi),
    fun l hl => ha l (hl.trans_eq heq)⟩

end Critical.Seed.Mesh
