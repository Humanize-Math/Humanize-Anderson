import Critical.ContactArc

/-! A comparison of two geometric meshes starting at the same time.
The terminal steps may be shortened independently or have length zero.
At any common observation time there is a shared pre-insertion face. -/
noncomputable section
namespace Critical.Seed.Mesh
open Set
set_option maxHeartbeats 260000

variable {β N M τ : ℝ} {a : Setup β}
    (r : Mesh a N τ) (p : Mesh a M τ) {j : ℕ} {x : ℝ}

theorem clock_before (hj : j ≤ r.k) (hp : j < p.k) : r.t j ≤ p.t j := by
  induction j with
  | zero => rw [r.start,p.start]
  | succ j ih =>
    rw [← p.full j hp]
    exact (r.step j hj).2.trans (mul_le_mul_of_nonneg_left
      (ih (Nat.le_of_succ_le hj) (Nat.lt_of_succ_lt hp)) (add_nonneg zero_le_one a.ratio.le))

theorem log_before (hj : j ≤ r.k) (hp : j < p.k) : r.logPoint j ≤ p.logPoint j := by
  rw [logPoint,logPoint,min_eq_left hj,min_eq_left hp.le]
  exact Real.log_le_log (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_le_sqrt (r.clock_before p hj hp))

theorem log_terminal (j : ℕ) : r.logPoint j ≤ r.logPoint r.k := by
  rw [logPoint,logPoint,min_self]
  exact Real.log_le_log (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_le_sqrt (r.increasing (min_le_right _ _) le_rfl))

theorem aligned (hj : j ≤ r.k) (hx : x ∈ r.arc j) (hu : x ≤ p.logPoint p.k) :
    ∃ i ≤ j, i ≤ p.k ∧ (∀ l ≤ i, r.t l = p.t l) ∧ x ∈ r.arc i ∧ x ∈ p.arc i := by
  classical
  have he : ∃ i, i ≤ j ∧ x ≤ r.logPoint (i+1) := ⟨j,le_rfl,hx.2⟩
  let i := Nat.find he
  obtain ⟨hi,hx'⟩ : i ≤ j ∧ x ≤ r.logPoint (i+1) := Nat.find_spec he
  have h₀ : i = 0 ∨ r.logPoint i < x := by
    rcases Nat.eq_zero_or_pos i with h|h
    · exact .inl h
    · exact .inr (lt_of_not_ge fun h' => Nat.find_min he (show i-1 < i by omega)
        ⟨by omega,by rwa [Nat.sub_add_cancel h]⟩)
  have hc : i = 0 ∨ i < r.k ∧ i < p.k := by
    rcases h₀ with h|h
    · exact .inl h
    have hr : i < r.k := (hi.trans hj).lt_of_ne (by
      intro heq
      rw [heq] at h
      exact (not_lt.mpr (hx.2.trans (r.log_terminal _))) h)
    refine .inr ⟨hr,lt_of_not_ge fun hp => ?_⟩
    exact (not_lt.mpr (hu.trans ((p.log_before r le_rfl (hp.trans_lt hr)).trans
      (r.logPoint_mono hp)))) h
  have hp : i ≤ p.k := hc.elim (fun h => h ▸ Nat.zero_le _) (fun h => h.2.le)
  have ht (l : ℕ) (hl : l ≤ i) : r.t l = p.t l := by
    rcases hc with h|h
    · rw [show l = 0 by omega,r.start,p.start]
    exact le_antisymm (r.clock_before p (hl.trans (hi.trans hj)) (hl.trans_lt h.2))
      (p.clock_before r (hl.trans hp) (hl.trans_lt h.1))
  have hl : r.logPoint i ≤ x := (r.logPoint_mono hi).trans hx.1
  refine ⟨i,hi,hp,ht,⟨hl,hx'⟩,?_,?_⟩
  · have hh : r.logPoint i = p.logPoint i := by
      rw [logPoint,logPoint,min_eq_left hp,min_eq_left (hi.trans hj),ht _ le_rfl]
    exact hh.ge.trans hl
  rcases lt_or_ge (i+1) p.k with h|h
  · rcases lt_or_ge i r.k with h'|h'
    · exact hx'.trans (r.log_before p h' h)
    exact hx'.trans ((r.log_terminal _).trans ((r.log_before p le_rfl
      (h'.trans_lt (Nat.lt_of_succ_lt h))).trans (p.logPoint_mono (by omega))))
  have heq : p.logPoint (i+1) = p.logPoint p.k := by
    rw [logPoint,logPoint,min_eq_right h,min_self]
  exact hu.trans_eq heq.symm

end Critical.Seed.Mesh
