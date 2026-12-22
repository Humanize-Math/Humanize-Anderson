import Critical.LocalMaskRadius

/-! The sum in the locality recursion. The preceding full intervals
gain a strict exponential factor, which absorbs the ratios of the squared
radii. The final shortened step is charged just once. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Cascade
variable {β N τ : ℝ} {s : Setup β} (r : Mesh s N τ)

def weight (c X : ℝ) := Real.exp (-c*X)

theorem weight_pos (c X : ℝ) : 0 < weight c X := Real.exp_pos _

theorem weight_anti {c X Y : ℝ} (hc : 0 < c) (h : X ≤ Y) : weight c Y ≤ weight c X :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc.le))

theorem cutoff {k c d e : ℝ} (hk : 0 < k) (_hc : 0 < c) (hd : c < d) (he : 0 < e) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X, A ≤ X → k*weight d X ≤ e*weight c X := by
  have hp := sub_pos.mpr hd
  refine ⟨max 1 (Real.log (k/e)/(d-c)),le_max_left _ _,fun X hX => ?_⟩
  have hh := (div_le_iff₀ hp).mp ((le_max_right _ _).trans hX)
  have he' : k/e ≤ weight c X / weight d X := by
    rw [weight,weight,← Real.exp_sub,← Real.log_le_iff_le_exp (div_pos hk he)]
    linarith only [hh]
  rw [div_le_div_iff₀ he (weight_pos _ _)] at he'
  exact he'.trans_eq (mul_comm _ _)

def debt (C c R : ℝ) (j : ℕ) :=
  ∑ k ∈ Finset.range j, s.M*(r.t (j+1)/r.t (k+1))*
    (C*weight c (R/Real.sqrt (r.t (k+1))))

theorem debt_step (C c R : ℝ) (j : ℕ) :
    debt r C c R (j+1) = r.t (j+2)/r.t (j+1) *
      (debt r C c R j + s.M*C*weight c (R/Real.sqrt (r.t (j+1)))) := by
  rw [debt,debt,Finset.sum_range_succ,mul_add,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have ht := r.pos (j+1)
    have hv := r.pos (k+1)
    field_simp
    ring
  · ring

variable {q C c η A R : ℝ}

def cost (s : Setup β) (C η : ℝ) := (1+s.g)*(η+s.M*C)

theorem cost_pos (s : Setup β) (hC : 0 < C) (he : 0 < η) : 0 < cost s C η :=
  mul_pos (add_pos zero_lt_one s.ratio) (add_pos_of_pos_of_nonneg he (mul_nonneg s.nonneg hC.le))

def Budget (s : Setup β) (C c η q A : ℝ) : Prop :=
  ∀ X, A ≤ X → cost s C η * weight (c*(q*Real.sqrt (1+s.g))) X ≤ η*weight c X

theorem budget (s : Setup β) (hC : 0 < C) (hc : 0 < c) (he : 0 < η)
    (hl : 1 < q*Real.sqrt (1+s.g)) : ∃ A : ℝ, 1 ≤ A ∧ Budget s C c η q A :=
  cutoff (cost_pos s hC he) hc (lt_mul_of_one_lt_right hc hl) he

private theorem next {j : ℕ} (hj : j+1 < r.k) (hC : 0 < C) (hc : 0 < c)
    (he : 0 < η) (_hl : 0 < q) (hu : q ≤ 1) (hr : 0 < R)
    (h : debt r C c (q*R) j ≤ η*weight c (R/Real.sqrt (r.t (j+1)))) :
    debt r C c (q*R) (j+1) ≤ cost s C η * weight c (q*R/Real.sqrt (r.t (j+1))) := by
  let v := Real.sqrt (r.t (j+1))
  have hv : 0 < v := Real.sqrt_pos.mpr (r.pos _)
  have hw := weight_anti hc (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hr.le hu) hv.le)
  have h₀ := h.trans (mul_le_mul_of_nonneg_left hw he.le)
  rw [debt_step,cost,mul_assoc (1+s.g),add_mul η (s.M*C)]
  have h₁ := (div_le_iff₀ (r.pos (j+1))).mpr (r.step (j+1) hj).2
  exact (mul_le_mul_of_nonneg_left (add_le_add h₀ le_rfl)
    (div_nonneg (r.pos _).le (r.pos _).le)).trans (mul_le_mul_of_nonneg_right h₁
    (add_nonneg (mul_nonneg he.le (weight_pos _ _).le)
      (mul_nonneg (mul_nonneg s.nonneg hC.le) (weight_pos _ _).le)))

theorem inside (hC : 0 < C) (hc : 0 < c) (he : 0 < η) (hl : 0 < q) (hu : q ≤ 1)
    (hA : Budget s C c η q A) (hr : 0 < R)
    (j : ℕ) (hj : j+1 < r.k) (hR : A ≤ R/Real.sqrt (r.t (j+1))) :
    debt r C c (q*R) j ≤ η*weight c (R/Real.sqrt (r.t (j+1))) := by
  induction j with
  | zero =>
    rw [debt,Finset.range_zero,Finset.sum_empty]
    exact mul_nonneg he.le (weight_pos _ _).le
  | succ j ih =>
    have hv := Real.sqrt_pos.mpr (r.pos (j+1))
    have hj' := Nat.lt_of_succ_lt hj
    have hh := ih hj' (hR.trans (div_le_div_of_nonneg_left hr.le hv
      (Real.sqrt_le_sqrt (r.step (j+1) hj').1)))
    refine (next r hj' hC hc he hl hu hr hh).trans (le_trans ?_ (hA _ hR))
    have hs : 0 < 1+s.g := add_pos zero_lt_one s.ratio
    have ha := Real.sqrt_pos.mpr hs
    have hw : Real.sqrt (r.t (j+2)) = Real.sqrt (1+s.g) * Real.sqrt (r.t (j+1)) := by
      rw [← r.full (j+1) hj,Real.sqrt_mul hs.le]
    rw [hw]
    apply le_of_eq
    congr 1
    unfold weight
    congr 1
    field_simp
    ring

theorem all_steps (hC : 0 < C) (hc : 0 < c) (he : 0 < η) (hl : 0 < q) (hu : q ≤ 1)
    (hA : Budget s C c η q A) (hr : 0 < R)
    (j : ℕ) (hj : j < r.k) (hR : A ≤ R/Real.sqrt (r.t (j+1))) :
    debt r C c (q*R) j ≤ cost s C η * weight (c*q) (R/Real.sqrt (r.t (j+1))) := by
  cases j with
  | zero =>
    rw [debt,Finset.range_zero,Finset.sum_empty]
    exact mul_nonneg (cost_pos s hC he).le (weight_pos _ _).le
  | succ j =>
    have hv := Real.sqrt_pos.mpr (r.pos (j+1))
    have hm := Real.sqrt_le_sqrt (r.step (j+1) hj).1
    have hh := inside r hC hc he hl hu hA hr j hj
      (hR.trans (div_le_div_of_nonneg_left hr.le hv hm))
    refine (next r hj hC hc he hl hu hr hh).trans (mul_le_mul_of_nonneg_left ?_
      (cost_pos s hC he).le)
    exact (weight_anti hc (div_le_div_of_nonneg_left (mul_pos hl hr).le hv hm)).trans_eq
      (by unfold weight; congr 1; ring)

end Cascade
end Critical.Shield
