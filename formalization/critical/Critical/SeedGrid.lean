import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric grid in squared heat radius

Use full steps of ratio 1+g up to the last step, which is truncated
at the prescribed terminal time. A run with equal endpoints has zero steps.
-/
noncomputable section
namespace Critical.Seed

theorem grid {g τ β N : ℝ} (hg : 0 < g) (ht : 0 < τ) (hb : 0 < β) (hn : 1 ≤ N)
    (hs : Real.exp (-6*N) ≤ τ) (he : τ ≤ Real.exp (-2*β*N)) :
    ∃ k : ℕ, ∃ t : ℕ → ℝ, t 0 = τ ∧ t k = Real.exp (-2*β*N) ∧
      (∀ j, 0 < t j) ∧ (∀ j ≤ k, t j ≤ 1) ∧
      (∀ j < k, t j ≤ t (j+1) ∧ t (j+1) ≤ (1+g)*t j) ∧
      (∀ j, j+1 < k → (1+g)*t j = t (j+1)) ∧
      (k:ℝ) ≤ (1+6/Real.log (1+g))*N := by
  let T := -2*β*N
  let ρ := Real.log (1+g)
  have hp := zero_lt_one.trans_le hn
  have hT : T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le) hp.le
  have hρ : 0 < ρ := Real.log_pos (by linarith only [hg])
  have hs' : -6*N ≤ Real.log τ := (Real.le_log_iff_exp_le ht).mpr hs
  have he' : Real.log τ ≤ T := (Real.log_le_iff_le_exp ht).mpr he
  let m := (T - Real.log τ)/ρ
  let k := ⌈m⌉₊
  let raw := fun j : ℕ => Real.exp (Real.log τ + (j:ℝ)*ρ)
  let t := fun j => min (Real.exp T) (raw j)
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr he') hρ.le
  have hk : T - Real.log τ ≤ (k:ℝ)*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil m)
  have hstep (j : ℕ) : raw (j+1) = (1+g)*raw j := by
    unfold raw
    rw [show Real.log τ + (↑(j+1):ℝ)*ρ = ρ + (Real.log τ + j*ρ) by push_cast; ring,
      Real.exp_add,show Real.exp ρ = 1+g from Real.exp_log (by positivity)]
  have hpre (j : ℕ) (hj : j < k) : t j = raw j := by
    have hu : (j:ℝ) < m := Nat.lt_ceil.mp hj
    have h := (lt_div_iff₀ hρ).mp hu
    exact min_eq_right (Real.exp_le_exp.mpr (by linarith only [h]))
  refine ⟨k,t,?_,?_,?_,?_,?_,?_,?_⟩
  · have h₀ : raw 0 = τ := by simp [raw,Real.exp_log ht]
    exact (min_eq_right (h₀.le.trans he)).trans h₀
  · exact min_eq_left (Real.exp_le_exp.mpr (by linarith only [hk]))
  · intro j
    exact lt_min (Real.exp_pos _) (Real.exp_pos _)
  · intro j _
    exact (min_le_left _ _).trans (Real.exp_le_one_iff.mpr hT)
  · intro j hj
    constructor
    · have hle : raw j ≤ raw (j+1) := by
        rw [hstep]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [hg])
      exact min_le_min le_rfl hle
    · rw [hpre j hj,← hstep]
      exact min_le_right _ _
  · intro j hj
    rw [hpre j (Nat.lt_of_succ_lt hj),hpre (j+1) hj,hstep]
  · have hu : m ≤ 6*N/ρ :=
      div_le_div_of_nonneg_right (by linarith only [hs',hT]) hρ.le
    calc
      (k:ℝ) ≤ m+1 := (Nat.ceil_lt_add_one hm).le
      _ ≤ 6*N/ρ+N := add_le_add hu hn
      _ = _ := by unfold ρ; ring

/-- A time strictly before the endpoint belongs to a half-open grid cell. -/
theorem locate {k : ℕ} {t : ℕ → ℝ} {s : ℝ} (hs : t 0 ≤ s) (he : s < t k) :
    ∃ j < k, t j ≤ s ∧ s < t (j+1) := by
  induction k with
  | zero => exact (not_lt_of_ge hs he).elim
  | succ k ih =>
    rcases lt_or_ge s (t k) with h | h
    · obtain ⟨j,hj,h₁,h₂⟩ := ih h
      exact ⟨j,Nat.lt_succ_of_lt hj,h₁,h₂⟩
    · exact ⟨k,Nat.lt_succ_self k,h,he⟩

/-- The terminal point is a separate possibility even on the empty grid. -/
theorem locate_closed {k : ℕ} {t : ℕ → ℝ} {s : ℝ} (hs : t 0 ≤ s) (he : s ≤ t k) :
    s = t k ∨ ∃ j < k, t j ≤ s ∧ s < t (j+1) :=
  he.eq_or_lt.imp_right (locate hs)

end Critical.Seed

