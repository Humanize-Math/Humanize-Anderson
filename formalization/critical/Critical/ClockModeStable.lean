import Critical.ClockModeSource
import Critical.ClockProfileBarrier

/-! A forward estimate for the projected spectral remainder along a finite path of insertions. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Stable
open Set

variable {F : ℕ → ℝ → ℝ} {a d t η ω l u M H ε : ℝ} {time : ℕ → ℝ} {n : ℕ}

def weight (η ω l u t : ℝ) :=
  η+ω*Real.exp (-ω*(t-l))+ω*Real.exp (-ω*(u-t))

def Equation (f : ℝ → ℝ) (M η ω l u a d : ℝ) : Prop :=
  ContinuousOn f (Icc a d) ∧ ∀ t ∈ Ioo a d, ∃ V h : ℝ,
    HasDerivAt f (-V*f t+h) t ∧ 3/2 ≤ V ∧ |h| ≤ M/8*weight η ω l u t

theorem Equation.step {f : ℝ → ℝ} (h : Equation f M η ω l u a d)
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hw : 0 < ω) (hu : ω ≤ 1) (ha : a ≤ d)
    (hH : 0 ≤ H) (hT : |f a| ≤ M/2*weight η ω l u a+H) :
    |f d| ≤ M/2*weight η ω l u d+H := by
  let G (t : ℝ) := M/2*weight η ω l u (-t) + H
  have hh : ContinuousOn (fun t => f (-t)) (Icc (-d) (-a)) :=
    h.1.comp (by fun_prop) (by
      intro t ht
      exact ⟨le_neg.mp ht.2,neg_le.mp ht.1⟩)
  have he (t : ℝ) (ht : t ∈ Ioo (-d) (-a)) : ∃ V v k : ℝ,
      HasDerivAt (fun s => f (-s)) (V*f (-t)+v) t ∧ HasDerivAt G k t ∧
        3/2 ≤ V ∧ |v| ≤ G t / 4 ∧ k ≤ G t := by
    obtain ⟨V,v,hv,hl,hf⟩ := h.2 (-t) ⟨lt_neg.mp ht.2,neg_lt.mp ht.1⟩
    refine ⟨V,-v, (M/2)*(ω^2*Real.exp (-ω*(-t-l))-
      ω^2*Real.exp (-ω*(u- -t))),?_,?_,hl,?_,?_⟩
    · convert hv.comp t (hasDerivAt_id' t).neg using 1
      ring
    · have h₀ := ((((hasDerivAt_id' t).neg.sub_const l).const_mul (-ω)).exp.const_mul ω).const_add η
      have h₁ := (((hasDerivAt_id' t).neg.const_sub u).const_mul (-ω)).exp.const_mul ω
      convert (((h₀.add h₁).const_mul (M/2)).add_const H) using 1
      ring
    · rw [abs_neg]
      unfold G
      linarith only [hf,hH]
    · refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ M/2)).trans
        (le_add_of_nonneg_right hH)
      have hs := mul_le_mul_of_nonneg_right (pow_le_of_le_one hw.le hu
        (by decide : (2:ℕ) ≠ 0)) (Real.exp_pos (-ω*(-t-l))).le
      unfold weight
      linarith only [hs,hη,show 0 ≤ ω^2*Real.exp (-ω*(u- -t)) by positivity,
        show 0 ≤ ω*Real.exp (-ω*(u- -t)) by positivity]
  have hz : |f (- -a)| ≤ G (-a) := by simpa only [G,neg_neg] using hT
  have hp := Backward.terminal_barrier (H:=G) (neg_le_neg ha) hh
    (by unfold G weight; fun_prop) he (by intro x; unfold G weight; positivity)
    hz (-d) (left_mem_Icc.mpr (neg_le_neg ha))
  simpa only [G,neg_neg] using hp

structure Run (F : ℕ → ℝ → ℝ) (time : ℕ → ℝ) (n : ℕ) (M η ω l u ε : ℝ) : Prop where
  positive : 0 ≤ η
  constant : 0 ≤ M
  rate : 0 < ω
  slow : ω ≤ 1
  order : ∀ j ≤ n, time j ≤ time (j+1)
  eqn : ∀ j ≤ n, ∀ t ∈ Icc (time j) (time (j+1)), t ≤ u →
    Equation (F j) M η ω l u (time j) t
  nonneg : 0 ≤ ε
  amount : n*ε ≤ M/2*η
  jump : ∀ j < n, time (j+1) ≤ u → |F j (time (j+1))-F (j+1) (time (j+1))| ≤ ε
  first : |F 0 (time 0)| ≤ M/2*weight η ω l u (time 0)

namespace Run
variable (h : Run F time n M η ω l u ε)
include h

theorem start (j : ℕ) (hj : j ≤ n) (hu : time j ≤ u) :
    |F j (time j)| ≤ M/2*weight η ω l u (time j)+j*ε := by
  induction j with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using h.first
  | succ j ih =>
    have hd := h.order j (Nat.le_of_succ_le hj)
    have he := h.eqn j (Nat.le_of_succ_le hj) _ (right_mem_Icc.mpr hd) hu
    have hh := he.step h.positive h.constant h.rate h.slow hd
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.nonneg) (ih (Nat.le_of_succ_le hj) (hd.trans hu))
    have ht := abs_sub_le (F (j+1) (time (j+1))) (F j (time (j+1))) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    rw [Nat.cast_succ]
    linarith only [ht,hh,h.jump j hj hu]

theorem bound (j : ℕ) (hj : j ≤ n) (ht : t ∈ Icc (time j) (time (j+1))) (hu : t ≤ u) :
    |F j t| ≤ M*weight η ω l u t := by
  have he := h.eqn j hj t ht hu
  have hh := he.step h.positive h.constant h.rate h.slow ht.1
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.nonneg) (h.start j hj (ht.1.trans hu))
  have hl : η ≤ weight η ω l u t := by
    have := h.rate
    unfold weight
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  linarith only [hh,h.amount,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hj : (j:ℝ) ≤ n) h.nonneg,mul_le_mul_of_nonneg_left hl h.constant]

end Run
end Critical.TwoLoop.Physical.Stable

