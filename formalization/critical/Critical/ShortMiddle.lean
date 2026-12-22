import Critical.ShortWeights
import PAM4D.BoundedKernelHilbertSchmidt

/-!
# Local Schur estimate for the middle operator in §13

The kernel representation is used only on the cutoff region and only
on vectors supported there. Neither the kernel nor its majorant needs
a uniform pointwise bound on the full torus.
-/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "τ" => (volume : Measure UnitTorus)
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 120000

/-- Spatial cutoff and local kernel data. The intended A is S V S.
J may be extended by zero off the local square. -/
structure Middle (C A : UnitTorusOperator) (N K : ℝ) where
  U : Set UnitTorus
  region : MeasurableSet U
  m : UnitTorus → ℂ
  meas_m : Measurable m
  small : ∀ x, ‖m x‖ ≤ 1
  support : ∀ x ∉ U, m x = 0
  cutoff : ∀ f : UnitTorusL2, ∀ᵐ x ∂τ, C f x = m x * f x
  H : UnitTorus × UnitTorus → ℂ
  meas_H : Measurable H
  kernel : ∀ f : UnitTorusL2, (∀ᵐ y ∂τ, y ∉ U → f y = 0) →
    ∀ᵐ x ∂τ, x ∈ U → A f x = ∫ y, H (x,y) * f y ∂τ
  J : UnitTorus × UnitTorus → ℝ
  meas_J : Measurable J
  nonneg : ∀ p, 0 ≤ J p
  row_int : ∀ x, Integrable (fun y => J (x,y)) τ
  col_int : ∀ y, Integrable (fun x => J (x,y)) τ
  rows : ∀ x, (∫ y, J (x,y) ∂τ) ≤ 1
  cols : ∀ y, (∫ x, J (x,y) ∂τ) ≤ 1
  bound : ∀ x ∈ U, ∀ y ∈ U, ‖H (x,y)‖ ≤ K*N^(-2/5:ℝ) * J (x,y)

namespace Middle

/-- Jensen on a row of mass at most one, with no division by its mass. -/
private theorem row_square {J : UnitTorus → ℝ} (hm : Measurable J)
    (hj : Integrable J τ) (hp : ∀ y, 0 ≤ J y) (hb : (∫ y, J y ∂τ) ≤ 1)
    (f : UnitTorusL2) (hi : Integrable (fun y => J y * ‖f y‖^2) τ) :
    Integrable (fun y => J y * ‖f y‖) τ ∧
    (∫ y, J y * ‖f y‖ ∂τ)^2 ≤ ∫ y, J y * ‖f y‖^2 ∂τ := by
  let R (y : UnitTorus) := J y * ‖f y‖
  have hr : Integrable R τ := by
    refine (hj.add hi).mono'
      (hm.mul (Lp.stronglyMeasurable f).measurable.norm).aestronglyMeasurable ?_
    filter_upwards with y
    change ‖J y * ‖f y‖‖ ≤ J y + J y * ‖f y‖^2
    rw [Real.norm_of_nonneg (mul_nonneg (hp y) (norm_nonneg _)),
      show J y + J y * ‖f y‖^2 = J y * (1 + ‖f y‖^2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (hp y)
    linarith only [sq_nonneg (‖f y‖-1),sq_nonneg ‖f y‖]
  refine ⟨hr,?_⟩
  let r := ∫ y, R y ∂τ
  have h : (∫ y, (2*r) * R y ∂τ) ≤ ∫ y, r^2 * J y + J y * ‖f y‖^2 ∂τ := by
    refine integral_mono (hr.const_mul _) ((hj.const_mul _).add hi) ?_
    intro y
    change 2*r*(J y*‖f y‖) ≤ r^2 * J y + J y * ‖f y‖^2
    linear_combination mul_nonneg (hp y) (sq_nonneg (r-‖f y‖))
  rw [integral_const_mul,integral_add (hj.const_mul _) hi,integral_const_mul] at h
  change 2*r*r ≤ r^2 * (∫ y, J y ∂τ) + _ at h
  change r^2 ≤ _
  linarith only [h,mul_le_of_le_one_right (sq_nonneg r) hb]

variable {C A : UnitTorusOperator} {N K : ℝ} (h : Middle C A N K)

private def energy (f : UnitTorusL2) (p : UnitTorus × UnitTorus) :=
  h.J p * ‖f p.2‖^2

private theorem column (f : UnitTorusL2) (y : UnitTorus) :
    (∫ x, h.energy f (x,y) ∂τ) ≤ ‖f y‖^2 := by
  change (∫ x, h.J (x,y) * ‖f y‖^2 ∂τ) ≤ _
  rw [integral_mul_const]
  exact mul_le_of_le_one_left (sq_nonneg _) (h.cols y)

private theorem energy_int (f : UnitTorusL2) :
    Integrable (h.energy f) ((τ).prod τ) := by
  have hm : Measurable (h.energy f) := h.meas_J.mul
    (((Lp.stronglyMeasurable f).measurable.norm.comp measurable_snd).pow_const 2)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun y => (h.col_int y).mul_const (‖f y‖^2),?_⟩
  have hr := hm.norm.stronglyMeasurable.integral_prod_left' (μ := τ)
  refine ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide)).mono'
    hr.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hh (x : UnitTorus) : ‖h.energy f (x,y)‖ = h.energy f (x,y) :=
    Real.norm_of_nonneg (mul_nonneg (h.nonneg _) (sq_nonneg _))
  simp_rw [hh]
  exact h.column f y

private theorem energy_total (f : UnitTorusL2) :
    (∫ x, ∫ y, h.energy f (x,y) ∂τ ∂τ) ≤ ‖f‖^2 := by
  have hi := h.energy_int f
  rw [← integral_prod _ hi,integral_prod_symm _ hi,← complexL2_integral_norm_sq]
  exact integral_mono hi.integral_prod_right
    ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide)) (h.column f)

private theorem localized (f : UnitTorusL2) :
    ∀ᵐ y ∂τ, y ∉ h.U → (C f) y = 0 := by
  filter_upwards [h.cutoff f] with y hy
  intro hout
  rw [hy,h.support y hout,zero_mul]

private theorem point (ha : 0 ≤ K*N^(-2/5:ℝ)) (f : UnitTorusL2) :
    ∀ᵐ x ∂τ, ‖(C*A*C) f x‖^2 ≤
      (K*N^(-2/5:ℝ))^2 * ∫ y, h.energy f (x,y) ∂τ := by
  let a := K*N^(-2/5:ℝ)
  filter_upwards [h.cutoff (A (C f)),h.kernel (C f) (h.localized f),
    (h.energy_int f).prod_right_ae] with x hc hk hi
  change ‖C (A (C f)) x‖^2 ≤ a^2 * _
  rw [hc]
  by_cases hx : x ∈ h.U
  · have hm : Measurable (fun y => h.J (x,y)) :=
      h.meas_J.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hr,hs⟩ := row_square hm (h.row_int x) (fun y => h.nonneg (x,y)) (h.rows x) f hi
    have hu : ‖h.m x * A (C f) x‖ ≤ a * (∫ y, h.J (x,y) * ‖f y‖ ∂τ) := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (h.small x)).trans ?_
      rw [hk hx,← integral_const_mul]
      refine norm_integral_le_of_norm_le (hr.const_mul a) ?_
      filter_upwards [h.cutoff f] with y hy
      rw [hy]
      by_cases hy' : y ∈ h.U
      · rw [norm_mul,norm_mul,← mul_assoc a]
        exact mul_le_mul (h.bound x hx y hy')
          (mul_le_of_le_one_left (norm_nonneg _) (h.small y))
          (by positivity) (mul_nonneg ha (h.nonneg _))
      · rw [h.support y hy',zero_mul,mul_zero,norm_zero]
        exact mul_nonneg ha (mul_nonneg (h.nonneg _) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  · rw [h.support x hx,zero_mul,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y =>
      mul_nonneg (h.nonneg (x,y)) (sq_nonneg _))

include h in
theorem middle (hn : 0 ≤ N) (hk : 0 ≤ K) : ‖C*A*C‖ ≤ K*N^(-2/5:ℝ) := by
  have ha := mul_nonneg hk (Real.rpow_nonneg hn (-2/5:ℝ))
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro f
  apply le_of_sq_le_sq _ (mul_nonneg ha (norm_nonneg _))
  rw [mul_pow,← complexL2_integral_norm_sq ((C*A*C) f)]
  refine (integral_mono_ae ((Lp.memLp ((C*A*C) f)).integrable_norm_pow (p := 2) (by decide))
    ((h.energy_int f).integral_prod_left.const_mul _) (h.point ha f)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.energy_total f) (sq_nonneg _)

end Middle
end Critical.ShortTest.ShortAt
