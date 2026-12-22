import Critical.RollingFirst
import Critical.RollingInclusive

noncomputable section
namespace Critical.Seed.Mesh
open Set

variable {β N τ : ℝ} {a : Setup β}
    (r : Mesh a N τ)

theorem final_span (t : ℝ) (ht : t = r.logPoint r.k) :
    r.firstFace t ≤ r.k ∧ r.k ≤ r.firstFace t + 2 ∧
    ∀ j, r.firstFace t ≤ j → j < r.k → r.logPoint (j+1) = t := by
  subst t
  obtain ⟨hl,_,hr⟩ := r.first_spec (r.logPoint_mono (Nat.zero_le r.k)) le_rfl
  refine ⟨hl,?_,?_⟩
  · by_contra! h
    exact (not_lt.mpr ((r.log_terminal _).trans hr)) (r.log_rise h)
  intro j hj _
  exact le_antisymm (r.log_terminal _) (hr.trans (r.logPoint_mono (Nat.succ_le_succ hj)))

end Critical.Seed.Mesh
