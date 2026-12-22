import Critical.StayKernel
import FixedMass.ScreeningWeightedSchur

/-!
# The low kernel and its complementary action

Use the row and column masses of the envelope to obtain a deterministic
Schur bound. The complementary high kernel acts on the same L² vector
as the original centered operator, even for a sample-dependent vector.
-/
noncomputable section
namespace Critical.Stay.Source.Kernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {d : Modes.Sample Ω}
  {S g : ℝ} {b : Source Q d S} (h : Kernel b g)

def lowKernel (x : Ω) (p : UnitTorus × UnitTorus) : ℂ :=
  if g^(3/4:ℝ) ≤ g*‖h.u x p.1 p.2‖ then 0 else h.full x p

theorem low_meas (x : Ω) : Measurable (h.lowKernel x) := by
  have hm : Measurable (fun p : UnitTorus × UnitTorus => h.u x p.1 p.2) :=
    h.meas_u.comp (measurable_const.prodMk measurable_id)
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.mul hm.norm))
    measurable_const (h.full_meas x)

theorem low_bounded (x : Ω) (p : UnitTorus × UnitTorus) :
    ‖h.lowKernel x p‖ ≤ h.B * |g| * h.B := by
  unfold lowKernel
  split
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg h.nonneg (abs_nonneg _)) h.nonneg
  · exact h.full_bound x p

theorem low_point (hg : 0 < g) (x : Ω) (p : UnitTorus × UnitTorus) :
    ‖h.lowKernel x p‖ ≤ |h.ρ p.1 p.2| * g^(3/4:ℝ) := by
  unfold lowKernel
  split
  · rw [norm_zero]
    positivity
  · rename_i hlt
    rw [full,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hlt) (abs_nonneg _)

private theorem section_bound {F : UnitTorus → ℂ} {r : UnitTorus → ℝ}
    {B C : ℝ} (hc : 0 ≤ C) (hf : Measurable F) (hr : Measurable r)
    (hb : ∀ y, |r y| ≤ B) (hi : (∫ y, |r y|) ≤ 1) (hm : ∀ y, ‖F y‖ ≤ |r y| * C) :
    (∫ y, ‖F y‖) ≤ C := by
  have ir : Integrable (fun y => |r y|) := by
    refine (integrable_const B).mono' hr.abs.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_abs]
    exact hb y
  have hu : Integrable (fun y => ‖F y‖) := by
    refine (ir.mul_const C).mono' hf.norm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hm y
  refine (integral_mono hu (ir.mul_const C) hm).trans ?_
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hc hi

def lo (x : Ω) : UnitTorusOperator :=
  boundedIntegralKernelOperator (h.low_meas x)
    (mul_nonneg (mul_nonneg h.nonneg (abs_nonneg _)) h.nonneg) (h.low_bounded x)

theorem low (hg : 0 < g) (x : Ω) : ‖h.lo x‖ ≤ g^(3/4:ℝ) := by
  have hp := Real.rpow_nonneg hg.le (3/4:ℝ)
  refine norm_boundedIntegralKernelOperator_le_of_schur (h.low_meas x)
    (mul_nonneg (mul_nonneg h.nonneg (abs_nonneg _)) h.nonneg) (h.low_bounded x) hp ?_ ?_
  · intro z
    exact section_bound hp ((h.low_meas x).comp (measurable_const.prodMk measurable_id))
      (h.meas_ρ.comp (measurable_const.prodMk measurable_id)) (h.rho_bounded z)
      (h.rows z) (fun y => h.low_point hg x (z,y))
  · intro y
    exact section_bound hp ((h.low_meas x).comp (measurable_id.prodMk measurable_const))
      (h.meas_ρ.comp (measurable_id.prodMk measurable_const)) (fun z => h.rho_bounded z y)
      (h.cols y) (fun z => h.low_point hg x (z,y))

theorem high_kernel (x : Ω) (f : UnitTorusL2) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), ((b.W x - h.lo x) f) z =
      ∫ y, (h.ρ z y : ℂ) * (g : ℂ) * h.high x z y * f y := by
  have he : ⇑(h.lo x f) =ᵐ[(volume : Measure UnitTorus)]
      boundedIntegralKernelFn volume (h.lowKernel x) f :=
    boundedIntegralKernelOperator_coe (h.low_meas x)
      (mul_nonneg (mul_nonneg h.nonneg (abs_nonneg _)) h.nonneg) (h.low_bounded x) f
  filter_upwards [h.kernel x f,he,Lp.coeFn_sub (b.W x f) (h.lo x f)] with z hz hl hs
  rw [ContinuousLinearMap.sub_apply,hs,Pi.sub_apply,hz,hl,boundedIntegralKernelFn]
  change (∫ y, h.full x (z,y) * f y) - (∫ y, h.lowKernel x (z,y) * f y) = _
  rw [← integral_sub (boundedIntegralKernel_slice (h.full_meas x) (h.full_bound x) f z)
    (boundedIntegralKernel_slice (h.low_meas x) (h.low_bounded x) f z)]
  refine integral_congr_ae ?_
  filter_upwards with y
  simp only [lowKernel,full,high]
  split <;> simp

end Critical.Stay.Source.Kernel
