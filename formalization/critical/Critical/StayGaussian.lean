import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian

/-!
# Exact comparison on the Gaussian contour of height one

Shift both the holomorphic factor and the Gaussian density. On the
shifted line the density has modulus exp(1/2) times the real density.
The contour argument takes place at strictly positive heights first.
Only almost-everywhere vertical limits are needed at the real axis.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Interval
set_option maxHeartbeats 850000

structure UpperBoundary (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}
  bounded : ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ 1
  boundary : ∀ᵐ t : ℝ ∂volume,
    Tendsto (fun y : ℝ => F ((t:ℂ) + (y:ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 (F t))

namespace UpperBoundary

private def line (t y : ℝ) : ℂ := (t:ℂ) + (y:ℂ)*Complex.I

private theorem re_line (t y : ℝ) : (line t y).re = t := by simp [line,Complex.mul_re]
private theorem im_line (t y : ℝ) : (line t y).im = y := by simp [line,Complex.mul_im]

private def density (z : ℂ) : ℂ :=
  (((Real.sqrt (2*Real.pi))⁻¹:ℝ):ℂ) * Complex.exp (((-(1/2):ℝ):ℂ) * z^2)

private theorem analytic : Differentiable ℂ density := by unfold density; fun_prop

private theorem pdf (t : ℝ) : gaussianPDFReal 0 1 t =
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2) * t^2) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  congr 2
  ring

private theorem density_real (t : ℝ) : density t = (gaussianPDFReal 0 1 t : ℂ) := by
  rw [density,pdf,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_pow]

private theorem density_norm (t y : ℝ) :
    ‖density (line t y)‖ = Real.exp (y^2/2) * gaussianPDFReal 0 1 t := by
  have he : ((((-(1/2):ℝ):ℂ) * (line t y)^2)).re = y^2/2 + -(1/2) * t^2 := by
    rw [sq,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,re_line,im_line]
    ring
  rw [density,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_exp,he,Real.exp_add,pdf,mul_left_comm]

private theorem pdf_zero : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hh := Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)
    (α := ℝ)).atTop_mul_const_of_neg (show (-(1/2):ℝ) < 0 by norm_num))
  simp only [Function.comp_def] at hh
  rw [show gaussianPDFReal 0 1 = _ from funext pdf]
  simpa only [mul_zero,mul_comm (-(1/2):ℝ)] using
    hh.const_mul (Real.sqrt (2*Real.pi))⁻¹

private def along (F : ℂ → ℂ) (y t : ℝ) := density (line t y) * F (line t y)

variable {F : ℂ → ℂ} (h : UpperBoundary F) {y : ℝ}
include h

private theorem line_cont (hy : 0 < y) : Continuous (fun t => F (line t y)) := by
  have hc : Continuous (fun t => line t y) := by unfold line; fun_prop
  exact continuous_iff_continuousOn_univ.mpr
    (h.diff.continuousOn.comp hc.continuousOn (fun t _ => by
      change 0 < (line t y).im
      rw [im_line]; exact hy))

private theorem bound (hy : 0 < y) (hu : y ≤ 1) (t : ℝ) :
    ‖along F y t‖ ≤ Real.exp (1/2) * gaussianPDFReal 0 1 t := by
  rw [along,norm_mul]
  have hi : 0 < (line t y).im := by rw [im_line]; exact hy
  refine (mul_le_of_le_one_right (norm_nonneg _) (h.bounded _ hi)).trans ?_
  rw [density_norm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (pow_le_one₀ hy.le hu) (by norm_num)))
    (gaussianPDFReal_nonneg _ _ _)

private theorem int (hy : 0 < y) (hu : y ≤ 1) : Integrable (along F y) := by
  have hc : Continuous (along F y) :=
    (analytic.continuous.comp (show Continuous (fun t => line t y) by unfold line; fun_prop)).mul
      (h.line_cont hy)
  exact ((integrable_gaussianPDFReal 0 1).const_mul (Real.exp (1/2))).mono'
    hc.aestronglyMeasurable (.of_forall (h.bound hy hu))

private theorem rectangle (hy : 0 < y) (t : ℝ) :
    (∫ x in -t..t, along F y x) - (∫ x in -t..t, along F 1 x) +
      Complex.I * (∫ u in y..1, along F u t) -
      Complex.I * (∫ u in y..1, along F u (-t)) = 0 := by
  have hd := analytic.differentiableOn.mul h.diff
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun z => density z * F z) (line (-t) y) (line t 1)
  simp only [re_line,im_line,smul_eq_mul] at hr
  apply hr
  apply hd.mono
  intro z hz
  exact lt_of_lt_of_le (lt_min hy zero_lt_one) hz.2.1

private theorem edge (hy : 0 < y) (hu : y ≤ 1) (x : ℝ → ℝ)
    (hx : ∀ t, (x t)^2 = t^2) :
    Tendsto (fun t => ∫ u in y..1, along F u (x t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he := (pdf_zero.const_mul (Real.exp (1/2))).mul_const |1-y|
  rw [mul_zero,zero_mul] at he
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) he
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hmem
  rw [uIoc_of_le hu] at hmem
  have hb := h.bound (hy.trans hmem.1) hmem.2 (x t)
  simpa only [pdf,hx] using hb

private theorem height (hy : 0 < y) (hu : y ≤ 1) :
    (∫ t, along F y t) = ∫ t, along F 1 t := by
  have hi := intervalIntegral_tendsto_integral (h.int hy hu) tendsto_neg_atTop_atBot tendsto_id
  have hj := intervalIntegral_tendsto_integral (h.int zero_lt_one le_rfl)
    tendsto_neg_atTop_atBot tendsto_id
  have hp := h.edge hy hu id (fun _ => rfl)
  have hn := h.edge hy hu (fun t => -t) (fun _ => neg_sq _)
  have hl := (((hi.sub hj).add (hp.const_mul Complex.I))).sub (hn.const_mul Complex.I)
  have hz : (∫ t, along F y t) - (∫ t, along F 1 t) +
      Complex.I * 0 - Complex.I * 0 = 0 := by
    apply tendsto_nhds_unique hl
    exact tendsto_const_nhds.congr' (.of_forall fun t => (h.rectangle hy t).symm)
  exact sub_eq_zero.mp (by simpa using hz)

private theorem shifted :
    (∫ t : ℝ, F (t:ℂ) ∂gaussianReal 0 1) = ∫ t, along F 1 t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [Complex.real_smul,← density_real]
  have hs : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u ≤ 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
          with u hu hv
      exact ⟨hu,hv.le⟩
  have hc : Tendsto (fun y => ∫ t, along F y t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t : ℝ, density t * F t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => Real.exp (1/2) * gaussianPDFReal 0 1 t)
      (hs.mono fun _ hy => (h.int hy.1 hy.2).aestronglyMeasurable)
      (hs.mono fun _ hy => .of_forall (h.bound hy.1 hy.2))
      ((integrable_gaussianPDFReal _ _).const_mul _) ?_
    filter_upwards [h.boundary] with t ht
    have hl : Continuous (line t) := by unfold line; fun_prop
    have hz : Tendsto (line t) (𝓝[>] 0) (𝓝 (t:ℂ)) := by
      simpa only [line,Complex.ofReal_zero,zero_mul,add_zero] using
        (hl.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    exact (analytic.continuous.continuousAt.tendsto.comp hz).mul ht
  apply tendsto_nhds_unique hc
  exact tendsto_const_nhds.congr' (hs.mono fun _ hy => (h.height hy.1 hy.2).symm)

theorem integrable_shift : Integrable (fun t : ℝ => F ((t:ℂ)+Complex.I)) (gaussianReal 0 1) := by
  have hc : Continuous (fun t : ℝ => F ((t:ℂ)+Complex.I)) := by
    simpa only [line,Complex.ofReal_one,one_mul] using h.line_cont zero_lt_one
  exact (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (.of_forall fun t => h.bounded _ (by simp))

end UpperBoundary

open UpperBoundary

/-- Only the average distance on the upper line is needed. -/
theorem compare_shift_average (F G : ℂ → ℂ) (hF : UpperBoundary F) (hG : UpperBoundary G) :
    ‖(∫ t : ℝ, F (t:ℂ) ∂gaussianReal 0 1) - ∫ t : ℝ, G (t:ℂ) ∂gaussianReal 0 1‖ ≤
      Real.exp (1/2) * ∫ t : ℝ, ‖F ((t:ℂ)+Complex.I) - G ((t:ℂ)+Complex.I)‖ ∂gaussianReal 0 1 := by
  rw [hF.shifted,hG.shifted,← integral_sub (hF.int zero_lt_one le_rfl)
    (hG.int zero_lt_one le_rfl)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change ‖along F 1 t - along G 1 t‖ = Real.exp (1/2) *
    (gaussianPDFReal 0 1 t • ‖F ((t:ℂ)+Complex.I) - G ((t:ℂ)+Complex.I)‖)
  simp only [along,← mul_sub,norm_mul,density_norm,one_pow,mul_assoc,smul_eq_mul]
  simp only [line,Complex.ofReal_one,one_mul]

/-- Unit shift with the exact Gaussian cost. -/
theorem compare_shift (F G : ℂ → ℂ) (hF : UpperBoundary F) (hG : UpperBoundary G)
    {B : ℝ} (hb : ∀ t : ℝ, ‖F ((t:ℂ)+Complex.I) - G ((t:ℂ)+Complex.I)‖ ≤ B) :
    ‖(∫ t : ℝ, F (t:ℂ) ∂gaussianReal 0 1) - ∫ t : ℝ, G (t:ℂ) ∂gaussianReal 0 1‖ ≤
      Real.exp (1/2) * B := by
  refine (compare_shift_average F G hF hG).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact (integral_mono (hF.integrable_shift.sub hG.integrable_shift).norm (integrable_const B)
    hb).trans_eq (by simp)

end Critical.Trajectory.FirstContact
