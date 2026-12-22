import Critical.Observable
import Mathlib.Analysis.Normed.Ring.Units

/-! §14, (Bcoer). Continue the inverse from the positive screened
reference operator to a damped node along a line of bounded perturbations.
The lower bound for the real and imaginary forms persists by convexity.
The construction on a finite mesh avoids a closed-range assumption on
the target unbounded operator. -/
noncomputable section
namespace Critical.Readout
open FixedMass PAM4D
open scoped InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def Coercive (T : Hamiltonian) (a b : ℝ) : Prop :=
  ∀ f : UnitTorusDomain, ‖(f:UnitTorusL2)‖^2 ≤
    a*(⟪T f,(f:UnitTorusL2)⟫_ℂ).re + b*(⟪T f,(f:UnitTorusL2)⟫_ℂ).im

variable {A T : Hamiltonian} {R H : Operator} {a b : ℝ}

theorem Coercive.estimate (h : Coercive T a b) (hi : IsDomainInverse T R) :
    ‖R‖ ≤ |a|+|b| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have he := h ⟨R x,hi.inDomain x⟩
  rw [hi.apply_inverse] at he
  let z := ⟪x,R x⟫_ℂ
  have hs : ‖R x‖^2 ≤ (|a|+|b|)*(‖x‖*‖R x‖) := by
    refine he.trans ?_
    rw [add_mul]
    refine add_le_add ((le_abs_self (a*z.re)).trans ?_) ((le_abs_self (b*z.im)).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm z).trans (norm_inner_le_norm x (R x))) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm z).trans (norm_inner_le_norm x (R x))) (abs_nonneg _)
  rcases (norm_nonneg (R x)).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  rw [sq,← mul_assoc] at hs
  exact le_of_mul_le_mul_right hs hz

private theorem next_inverse (hr : IsDomainInverse A R)
    (h : ∀ f, T f = A f + H (f : UnitTorusL2)) (hs : ‖H‖*‖R‖ < 1) :
    ∃ S, IsDomainInverse T S := by
  let J : Operator := 1 - -(H * R)
  have hj : IsUnit J := (Units.oneSub (-(H * R)) (by
    rw [norm_neg]; exact (norm_mul_le H R).trans_lt hs)).isUnit
  have ht (x : UnitTorusL2) : T ⟨R x,hr.inDomain x⟩ = J x := by
    rw [h,hr.apply_inverse]
    simp [J]
  refine ⟨R * Ring.inverse J,fun x => hr.inDomain _,?_,?_⟩
  · intro x
    change T ⟨R (Ring.inverse J x),hr.inDomain _⟩ = x
    rw [ht]
    exact congrArg (fun U : Operator => U x) (Ring.mul_inverse_cancel J hj)
  · intro f
    have he : T f = J (A f) := by
      rw [← ht]
      exact congrArg T (Subtype.ext (hr.inverse_apply f).symm)
    rw [he]
    change R ((Ring.inverse J * J) (A f)) = ↑f
    rw [Ring.inverse_mul_cancel J hj]
    exact hr.inverse_apply f

private def line (A T : Hamiltonian) (t : ℝ) : Hamiltonian :=
  ((1-t:ℝ):ℂ) • A + (t:ℂ) • T

private theorem middle (ha : Coercive A a b) (ht : Coercive T a b)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Coercive (line A T t) a b := by
  intro f
  simp only [line,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_smul_left,
    Complex.conj_ofReal,Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left (ha f) (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left (ht f) h₀]

private theorem step {s t : ℝ} (h : ∀ f, T f = A f + H (f : UnitTorusL2)) (f : UnitTorusDomain) :
    line A T t f = line A T s f + (((t-s:ℝ):ℂ) • H) (f : UnitTorusL2) := by
  simp only [line,LinearMap.add_apply,LinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    h f,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem Coercive.solve (ha : Coercive A a b) (ht : Coercive T a b)
    (hr : IsDomainInverse A R) (h : ∀ f, T f = A f + H (f : UnitTorusL2)) :
    ∃ S, IsDomainInverse T S ∧ ‖S‖ ≤ |a|+|b| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (‖H‖*(|a|+|b|))
  have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have aux (k : ℕ) (hk : k ≤ n) : ∃ S, IsDomainInverse (line A T (k/n:ℝ)) S := by
    induction k with
    | zero => exact ⟨R,by simpa [line] using hr⟩
    | succ k ih =>
      have hkn := Nat.le_of_succ_le hk
      obtain ⟨U,hu⟩ := ih hkn
      have hb := (middle ha ht (by positivity : 0 ≤ (k:ℝ)/n)
        ((div_le_one hp).mpr (by exact_mod_cast hkn))).estimate hu
      refine next_inverse hu (step h) ?_
      have hsm := norm_smul_le (((((k+1:ℕ):ℝ)/n - (k:ℝ)/n:ℝ) : ℂ)) H
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsm (norm_nonneg U)) ?_
      rw [Complex.norm_real,Real.norm_eq_abs,Nat.cast_succ,← sub_div,
        add_sub_cancel_left,abs_of_pos (by positivity),one_div,mul_assoc,inv_mul_eq_div]
      exact (div_lt_one hp).mpr ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt hn)
  obtain ⟨S,hs⟩ := aux n le_rfl
  have hh : IsDomainInverse T S := by simpa [line,div_self hp.ne'] using hs
  exact ⟨S,hh,ht.estimate hh⟩

/-- Input to a damped line. A and its inverse are available at the
reference screening radius. No inverse at the desired node is included. -/
structure Entrance (T : Hamiltonian) (M : ℝ) where
  A : Hamiltonian
  R : Operator
  H : Operator
  a : ℝ
  b : ℝ
  reference : IsDomainInverse A R
  shift : ∀ f, T f = A f + H (f : UnitTorusL2)
  start : Coercive A a b
  finish : Coercive T a b
  bound : |a|+|b| ≤ M

theorem Entrance.solve {M : ℝ} (h : Entrance T M) : ∃ S, IsDomainInverse T S ∧ ‖S‖ ≤ M := by
  obtain ⟨S,hs,hb⟩ := Coercive.solve h.start h.finish h.reference h.shift
  exact ⟨S,hs,hb.trans h.bound⟩

end Critical.Readout
