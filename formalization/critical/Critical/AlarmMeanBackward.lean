import Critical.AlarmMassBootstrap
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Backward projection on a piecewise smooth path. The term H*b in
the derivative error accounts for replacing the heat trace by its
continuum value, with no rate imposed on the matrix convergence. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Set
set_option maxHeartbeats 850000

structure Backward (k : ℕ) (t : ℕ → ℝ) (a b : ℕ → ℝ → ℝ) (I H N : ℝ) : Prop where
  positive : 0 < N
  small : 0 ≤ H
  one : H ≤ 1
  span : |I| ≤ 1
  ordered : ∀ j ≤ k, t j ≤ t (j+1)
  cont : ∀ j ≤ k, ContinuousOn (a j) (Icc (t j) (t (j+1))) ∧
    ContinuousOn (b j) (Icc (t j) (t (j+1)))
  sign : ∀ j ≤ k, ∀ x ∈ Icc (t j) (t (j+1)), 0 ≤ b j x
  flow : ∀ j ≤ k, ∀ x ∈ Ioo (t j) (t (j+1)), ∃ u v,
    HasDerivAt (a j) u x ∧ HasDerivAt (b j) v x ∧
      |u-2*a j x-2*I*b j x| ≤ H/N + H*Real.exp (-(x-t 0)) + H*b j x ∧ |v| ≤ H/N
  cut : |a k (t (k+1))| + b k (t (k+1)) ≤ H
  jump : ∀ j < k, |a (j+1) (t (j+1))-a j (t (j+1))| ≤ H/N/N ∧
    |b (j+1) (t (j+1))-b j (t (j+1))| ≤ H/N/N

namespace Backward
variable {k : ℕ} {t : ℕ → ℝ} {a b : ℕ → ℝ → ℝ} {I H N : ℝ}

def ceiling (k : ℕ) (t : ℕ → ℝ) (H N : ℝ) (j : ℕ) (x : ℝ) :=
  3*(H/N) + H*Real.exp (-(x-t 0)) + H*Real.exp (-(t (k+1)-x)) +
    3*((k:ℝ)-j)*(H/N/N)

def adjusted (a b : ℕ → ℝ → ℝ) (I H s : ℝ) (j : ℕ) (x : ℝ) :=
  s*(a j x+I*b j x)-H*b j x

private theorem radial {d e : ℝ} (hd : d ≤ e) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc d e))
    (hf : ∀ x ∈ Ioo d e, ∃ u, HasDerivAt f u x ∧ 2*f x ≤ u)
    (he : f e ≤ 0) : ∀ x ∈ Icc d e, f x ≤ 0 := by
  let g := fun x => Real.exp (-2*x)*f x
  have hh (x : ℝ) (hx : x ∈ interior (Icc d e)) :
      ∃ v, HasDerivAt g v x ∧ 0 ≤ v := by
    rw [interior_Icc] at hx
    obtain ⟨u,hu,hu'⟩ := hf x hx
    refine ⟨_,(((hasDerivAt_id' x).const_mul (-2:ℝ)).exp.mul hu),?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu' (Real.exp_pos (-2*x)).le]
  have hg := monotoneOn_of_deriv_nonneg (convex_Icc d e)
    (show ContinuousOn g (Icc d e) by unfold g; fun_prop)
    (fun x hx => (hh x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => (hh x hx).choose_spec.1.deriv.symm ▸ (hh x hx).choose_spec.2)
  intro x hx
  have ht := hg hx (right_mem_Icc.mpr hd) hx.2
  exact nonpos_of_mul_nonpos_right
    (ht.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le he)) (Real.exp_pos _)

variable (d : Backward k t a b I H N) {s : ℝ} (hs : |s| = 1)
include d hs

private theorem segment (j : ℕ) (hj : j ≤ k) (x : ℝ) (hx : x ∈ Ioo (t j) (t (j+1))) :
    ∃ u, HasDerivAt (fun z => adjusted a b I H s j z - ceiling k t H N j z) u x ∧
      2*(adjusted a b I H s j x - ceiling k t H N j x) ≤ u := by
  obtain ⟨u,v,hu,hv,he,hv'⟩ := d.flow j hj x hx
  have h₁ := ((hu.add (hv.const_mul I)).const_mul s).sub (hv.const_mul H)
  have h₂ := ((((hasDerivAt_id' x).sub_const (t 0)).neg.exp.const_mul H).const_add (3*(H/N))).add
    (((hasDerivAt_id' x).const_sub (t (k+1))).neg.exp.const_mul H)
  refine ⟨_,h₁.sub (h₂.add_const (3*((k:ℝ)-j)*(H/N/N))),?_⟩
  have hh : |s*(u-2*a j x-2*I*b j x)| ≤ H/N+H*Real.exp (-(x-t 0))+H*b j x := by
    rw [abs_mul,hs,one_mul]; exact he
  have h₃ : |s*I*v| ≤ H/N := by
    rw [abs_mul,abs_mul,hs,one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) d.span).trans hv'
  have h₄ : |H*v| ≤ H/N := by
    rw [abs_mul,abs_of_nonneg d.small]
    exact (mul_le_of_le_one_left (abs_nonneg _) d.one).trans hv'
  have h₅ : 0 ≤ H/N := div_nonneg d.small d.positive.le
  have h₆ := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj : (j:ℝ) ≤ k))
    (div_nonneg h₅ d.positive.le)
  unfold adjusted ceiling
  linarith only [(abs_le.mp hh).1,(abs_le.mp h₃).1,(abs_le.mp h₄).2,h₅,h₆,
    mul_nonneg d.small (d.sign _ hj _ (Ioo_subset_Icc_self hx)),
    mul_nonneg d.small (Real.exp_pos (-(x-t 0))).le,
    mul_nonneg d.small (Real.exp_pos (-(t (k+1)-x))).le]

private theorem boundary (j : ℕ) (hj : j < k) :
    adjusted a b I H s j (t (j+1))-ceiling k t H N j (t (j+1)) ≤
      adjusted a b I H s (j+1) (t (j+1))-ceiling k t H N (j+1) (t (j+1)) := by
  obtain ⟨ha,hb⟩ := d.jump j hj
  let x := t (j+1)
  have h₁ : |s*(a (j+1) x-a j x)| ≤ H/N/N := by rw [abs_mul,hs,one_mul]; exact ha
  have h₂ : |s*I*(b (j+1) x-b j x)| ≤ H/N/N := by
    rw [abs_mul,abs_mul,hs,one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) d.span).trans hb
  have h₃ : |H*(b (j+1) x-b j x)| ≤ H/N/N := by
    rw [abs_mul,abs_of_nonneg d.small]
    exact (mul_le_of_le_one_left (abs_nonneg _) d.one).trans hb
  unfold adjusted ceiling
  simp only [Nat.cast_add,Nat.cast_one]
  unfold x at h₁ h₂ h₃
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).2]

private theorem signed (j : ℕ) (hj : j ≤ k) :
    ∀ x ∈ Icc (t j) (t (j+1)), adjusted a b I H s j x ≤ ceiling k t H N j x := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have hb := d.sign k le_rfl _ (right_mem_Icc.mpr (d.ordered k le_rfl))
    have ht : adjusted a b I H s k (t (k+1))-ceiling k t H N k (t (k+1)) ≤ 0 := by
      have hh : |s*(a k (t (k+1))+I*b k (t (k+1)))| ≤ H := by
        rw [abs_mul,hs,one_mul]
        refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans d.cut)
        rw [abs_mul,abs_of_nonneg hb]
        exact mul_le_of_le_one_left hb d.span
      unfold adjusted ceiling
      simp only [sub_self,neg_zero,Real.exp_zero,mul_one,mul_zero,zero_mul,add_zero]
      linarith only [(abs_le.mp hh).2,mul_nonneg d.small hb,
        div_nonneg d.small d.positive.le,
        mul_nonneg d.small (Real.exp_pos (-(t (k+1)-t 0))).le]
    have hc := (d.cont k le_rfl).1
    have hc' := (d.cont k le_rfl).2
    exact fun x hx => sub_nonpos.mp (radial (d.ordered k le_rfl)
      (by unfold adjusted ceiling; fun_prop) (d.segment hs k le_rfl) ht x hx)
  | of_succ j hj ih =>
    have ht := (d.boundary hs j hj).trans (sub_nonpos.mpr
      (ih _ (left_mem_Icc.mpr (d.ordered _ hj))))
    have hc := (d.cont j hj.le).1
    have hc' := (d.cont j hj.le).2
    exact fun x hx => sub_nonpos.mp (radial (d.ordered j hj.le)
      (by unfold adjusted ceiling; fun_prop) (d.segment hs j hj.le) ht x hx)

omit hs in
theorem error (j : ℕ) (hj : j ≤ k) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) :
    |a j x+I*b j x| ≤ H*b j x+ceiling k t H N j x := by
  have hp := d.signed (abs_one : |(1:ℝ)| = 1) j hj x hx
  have hm := d.signed (by norm_num : |(-1:ℝ)| = 1) j hj x hx
  unfold adjusted at hp hm
  exact abs_le.mpr ⟨by linarith only [hm],by linarith only [hp]⟩

end Backward
end Critical.Shield.Alarm.Mass
