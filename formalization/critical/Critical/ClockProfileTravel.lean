import Critical.ClockProfilePrimitive

/-! The projected kinetic estimate on a finite schedule. The moving
trace is controlled from its initial value, its raw jump sizes and
the two projected contractions. No uniform kinetic hypothesis on the
arcs enters this propagation. -/
noncomputable section
namespace Critical.TwoLoop.Profile
open Set
set_option maxHeartbeats 420000

variable {i z b E J α U P C N K δ l u ω t : ℝ}

private theorem diff_lower {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ d ≤ e) :
    f b-f a ≤ g b-g a := by
  have hh := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hg.sub hf)
    (by
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d,e,h₁,h₂,_⟩ := hd t ht
      exact (h₂.sub h₁).differentiableAt.differentiableWithinAt)
    (by
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d,e,h₁,h₂,h₃⟩ := hd t ht
      rw [(h₂.sub h₁).deriv]
      exact sub_nonneg.mpr h₃)
  have he := hh (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [Pi.sub_apply] at he
  linarith only [he]

theorem diff_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ |d| ≤ slope i C N l u ω t) :
    |f b| ≤ |f a| + (primitive i C N l u ω b - primitive i C N l u ω a) := by
  have hg : ContinuousOn (primitive i C N l u ω) (Icc a b) :=
    fun t _ => (derivative _ _ _ _ _ _ t).continuousAt.continuousWithinAt
  have hh := diff_lower hab hf hg (fun t ht => by
    obtain ⟨d,hd,he⟩ := hd t ht
    exact ⟨_,_,hd,derivative _ _ _ _ _ _ _,(le_abs_self d).trans he⟩)
  have hh' := diff_lower hab hf.neg hg (fun t ht => by
    obtain ⟨d,hd,he⟩ := hd t ht
    exact ⟨_,_,hd.neg,derivative _ _ _ _ _ _ _,(neg_le_abs d).trans he⟩)
  simp only [Pi.neg_apply] at hh'
  rw [abs_le]
  constructor <;> linarith only [hh,hh',le_abs_self (f a),neg_le_abs (f a)]

variable {n : ℕ} {S R : ℕ → ℝ} {T : ℕ → ℝ → ℝ}

def jump (S R : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (j : ℕ) :=
  |T j (R j)-S j| + |S (j+1)-T j (R (j+1))|

structure Travel (S R : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (n : ℕ) (i C N l u ω : ℝ) : Prop where
  positive : 0 < C
  scale : 0 < N
  rate : 0 < ω
  before : l ≤ R 0
  after : R n ≤ u
  length : R n-R 0 ≤ 4*N
  ordered : Monotone R
  start : |S 0| ≤ C/N
  paid : (∑ j ∈ Finset.range n, jump S R T j) ≤ C/N
  cont : ∀ j < n, ContinuousOn (T j) (Icc (R j) (R (j+1)))
  diff : ∀ j < n, ∀ t ∈ Ioo (R j) (R (j+1)),
    ∃ d, HasDerivAt (T j) d t ∧ |d| ≤ slope i C N l u ω t

def allowance (i C : ℝ) := 2*C + C^2*((i^2+2*C)*4+4)

namespace Travel
variable (h : Travel S R T n i C N l u ω)
include h

theorem piece {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ Icc (R j) (R (j+1))) :
    |T j t| ≤ |T j (R j)| + (primitive i C N l u ω t - primitive i C N l u ω (R j)) :=
  diff_bound ht.1 ((h.cont j hj).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => h.diff j hj s ⟨hs.1,hs.2.trans_le ht.2⟩)

theorem nodes (j : ℕ) (hj : j ≤ n) :
    |S j| ≤ C/N + (∑ k ∈ Finset.range j, jump S R T k) +
      (primitive i C N l u ω (R j) - primitive i C N l u ω (R 0)) := by
  induction j with
  | zero => simpa using h.start
  | succ j ih =>
    have ho := h.ordered (Nat.le_succ j)
    have he := h.piece hj (right_mem_Icc.mpr ho)
    have h₁ := abs_sub_abs_le_abs_sub (T j (R j)) (S j)
    have h₂ := abs_sub_abs_le_abs_sub (S (j+1)) (T j (R (j+1)))
    rw [Finset.sum_range_succ,jump]
    linarith only [ih (Nat.le_of_succ_le hj),he,h₁,h₂]

private theorem partial_paid (j : ℕ) (hj : j ≤ n) :
    (∑ k ∈ Finset.range j, jump S R T k) ≤ C/N :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))).trans h.paid

private theorem cost (t : ℝ) (ht : t ≤ R n) :
    C/N+C/N+(primitive i C N l u ω t-primitive i C N l u ω (R 0)) ≤ allowance i C/N := by
  refine (add_le_add le_rfl (primitive_diff h.positive h.scale h.rate h.before
    (ht.trans h.after) ((sub_le_sub_right ht _).trans h.length))).trans_eq ?_
  unfold allowance
  ring

theorem at_node {j : ℕ} (hj : j ≤ n) : |S j| ≤ allowance i C/N :=
  (h.nodes j hj).trans ((add_le_add (add_le_add le_rfl (h.partial_paid j hj))
    le_rfl).trans (h.cost _ (h.ordered hj)))

theorem inside {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ Icc (R j) (R (j+1))) :
    |T j t| ≤ allowance i C/N := by
  have hp := h.partial_paid (j+1) hj
  rw [Finset.sum_range_succ,jump] at hp
  have he := h.cost t (ht.2.trans (h.ordered hj))
  have h₁ := abs_sub_abs_le_abs_sub (T j (R j)) (S j)
  linarith only [h.nodes j hj.le,h.piece hj ht,h₁,hp,he,abs_nonneg (S (j+1)-T j (R (j+1)))]

end Travel
end Critical.TwoLoop.Profile
