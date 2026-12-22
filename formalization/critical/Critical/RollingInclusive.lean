import Critical.RadialCompareClock

/-! A longer radial schedule has no extra insertions up to and
including the final radius of the shorter schedule. The full steps
are strictly increasing. Only a terminal step can have length zero. -/
noncomputable section
namespace Critical.Seed.Mesh
open Set
set_option maxHeartbeats 260000

variable {β N M τ τ' x : ℝ} {a : Setup β}
    (r : Mesh a N τ) (p : Mesh a M τ') {j : ℕ}

theorem log_rise (hj : j+1 < r.k) : r.logPoint j < r.logPoint (j+1) := by
  rw [logPoint,logPoint,min_eq_left (show j ≤ r.k by omega),min_eq_left hj.le]
  apply Real.log_lt_log (Real.sqrt_pos.mpr (r.pos _))
  apply Real.sqrt_lt_sqrt (r.pos j).le
  rw [← r.full _ hj]
  exact lt_mul_of_one_lt_left (r.pos j) (lt_add_of_pos_right _ a.ratio)

theorem inclusive_arc (he : τ = τ') (hj : j ≤ r.k) (ht : x ∈ r.arc j)
    (hu : x < r.logPoint r.k) (hv : x ≤ p.logPoint p.k) :
    j ≤ p.k ∧ x ∈ p.arc j ∧ ∀ l ≤ j, r.t l = p.t l := by
  subst τ'
  have hr : j < r.k := hj.lt_of_ne (by
    intro heq
    subst j
    exact (not_le.mpr hu) ht.1)
  have hp : j ≤ p.k := by
    by_contra! h
    have hh := (p.log_before r le_rfl (h.trans hr)).trans_lt
      ((r.log_rise (show p.k+1 < r.k by omega)).trans_le (r.logPoint_mono h))
    exact (not_lt.mpr hv) (hh.trans_le ht.1)
  refine ⟨hp,⟨(p.log_before r hp hr).trans ht.1,?_⟩,?_⟩
  · rcases lt_or_ge (j+1) p.k with h|h
    · exact ht.2.trans (r.log_before p hr h)
    exact hv.trans (p.logPoint_mono h)
  intro l hl
  rcases (hl.trans hp).eq_or_lt with he|hl'
  · have h₀ : r.logPoint l = p.logPoint l := by
      refine le_antisymm ?_ (p.log_before r he.le (hl.trans_lt hr))
      exact ((r.logPoint_mono hl).trans ht.1).trans (hv.trans_eq (congrArg p.logPoint he.symm))
    have hh := congrArg (fun u => RealAxis.HeatSymbol.time (-u)) h₀
    simpa only [r.logPoint_time,p.logPoint_time,min_eq_left (hl.trans hj),min_eq_left he.le] using hh
  exact le_antisymm (r.clock_before p (hl.trans hj) hl')
    (p.clock_before r hl'.le (hl.trans_lt hr))

end Critical.Seed.Mesh
