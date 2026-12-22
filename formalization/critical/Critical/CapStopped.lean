import Critical.CapRadial

/-! Any two ordered faces of a controlled prefix give a radial run.
A scheduled insertion can occur at either endpoint, or on a
zero-length interval. The last interval has no insertion. -/
noncomputable section
namespace Critical.Cap
open Set
set_option maxHeartbeats 320000

structure Stopped (r : ℕ → ℝ) (M : ℕ → ℝ → ℝ) (j : ℕ) (v q A e : ℝ) : Prop where
  positive : 0 < q
  drift_nonneg : 0 ≤ A
  cost_nonneg : 0 ≤ e
  small : ((j:ℝ)+1)*e ≤ 1
  ordered : Monotone r
  last : v ∈ Icc (r j) (r (j+1))
  cont : ∀ l ≤ j, ContinuousOn (M l) (Icc (r l) (r (l+1)))
  smooth : ∀ l ≤ j, ∀ t ∈ Ioo (r l) (r (l+1)), t ≤ v →
    HasDerivAt (M l) (deriv (M l) t) t ∧ Real.exp (2*t) * |deriv (M l) t| ≤ A*q
  insert : ∀ l < j, Real.exp (2*r (l+1)) *
    |M (l+1) (r (l+1)) - M l (r (l+1))| ≤ e*q

namespace Stopped
variable {r : ℕ → ℝ} {M : ℕ → ℝ → ℝ} {i j : ℕ} {u v q A e B : ℝ}
  (h : Stopped r M j v q A e)
include h

theorem radial (hB : 100*(A+1) < B) (hi : i ≤ j) (hu : u ∈ Icc (r i) (r (i+1))) (hv : u ≤ v) :
    Nonempty (Radial B q (Real.exp (2*u)*M i u) (Real.exp (2*v)*M j v)
      (Real.exp (2*(v-u)))) := by
  let k := j-i+1
  let t (l : ℕ) := min v (max u (r (i+l)))
  have ht : Monotone t := fun _ _ hab =>
    min_le_min le_rfl (max_le_max le_rfl (h.ordered (Nat.add_le_add_left hab i)))
  have h₀ : t 0 = u := by simp only [t,add_zero,max_eq_left hu.1,min_eq_right hv]
  have h₁ : i+k = j+1 := by unfold k; omega
  have hk : t k = v := by
    unfold t
    rw [h₁,min_eq_left (le_max_of_le_right h.last.2)]
  have he (l : ℕ) (hl : l < k) : i+l ≤ j := by unfold k at hl; omega
  have edge (l : ℕ) (hl : l < k) : r (i+l) ≤ t l ∧ t (l+1) ≤ r (i+l+1) := by
    refine ⟨le_min ((h.ordered (he l hl)).trans h.last.1) (le_max_right _ _),?_⟩
    exact (min_le_right _ _).trans (max_le (hu.2.trans (h.ordered (by omega))) le_rfl)
  have diff (l : ℕ) (hl : l < k) (s : ℝ) (hs : s ∈ Ioo (t l) (t (l+1))) :=
    h.smooth (i+l) (he _ hl) s
      ⟨(edge l hl).1.trans_lt hs.1,hs.2.trans_le (edge l hl).2⟩
      (hs.2.le.trans (min_le_left _ _))
  refine ⟨⟨k,t,(fun l => M (min (i+l) j) (t l)),(fun l => M (i+l)),
    (fun l => deriv (M (i+l))),(fun _ => e),A,h.positive,h.drift_nonneg,hB,?_,ht,
    ?_,?_,?_,?_,?_,fun l hl s hs => (diff l hl s hs).1,
    fun l hl s hs => (diff l hl s hs).2,?_⟩⟩
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h.cost_nonneg) h.small
    exact_mod_cast (show k ≤ j+1 by unfold k; omega)
  · rw [h₀,hk]
  · simp only [h₀,add_zero,min_eq_left hi]
  · simp only [hk,h₁,min_eq_right (Nat.le_succ j)]
  · intro l hl
    simp only [min_eq_left (he l hl)]
  · intro l hl
    exact (h.cont _ (he l hl)).mono (Icc_subset_Icc (edge l hl).1 (edge l hl).2)
  · intro l hl
    dsimp only
    rcases (he l hl).eq_or_lt with hlj|hlj
    · rw [← Nat.add_assoc,hlj,min_eq_right (Nat.le_succ j),sub_self,abs_zero,mul_zero]
      exact mul_nonneg h.cost_nonneg h.positive.le
    · have hlast : t (l+1) = r (i+l+1) :=
        le_antisymm (edge l hl).2 (edge (l+1) (by unfold k; omega)).1
      rw [← Nat.add_assoc,min_eq_left hlj,hlast]
      exact h.insert (i+l) hlj

end Stopped
end Critical.Cap
