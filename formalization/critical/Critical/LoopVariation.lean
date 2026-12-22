import Critical.LoopTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Logarithmic dilation of a compactly supported profile. The derivative
has zero mass and the same support as the density, uniformly near zero. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

def velocity (m : UnitTorusMollifier) (x : X) :=
  4 * m.φ x + fderiv ℝ m.φ x x

theorem velocity_smooth : ContDiff ℝ ∞ (velocity m) :=
  (contDiff_const.mul m.smooth).add
    ((contDiff_infty_iff_fderiv.mp m.smooth).2.clm_apply contDiff_id)

theorem velocity_support (x : X) (hx : m.radius < ‖x‖) : velocity m x = 0 := by
  have he : m.φ =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono m.support
  simp [velocity,m.support x hx,he.fderiv_eq]

theorem velocity_deriv (x : X) (u : ℝ) :
    HasDerivAt (fun h => Real.exp h ^ 4 * m.φ (Real.exp h • x))
      (Real.exp u ^ 4 * velocity m (Real.exp u • x)) u := by
  have hd := (m.smooth.differentiable (by simp) (Real.exp u • x)).hasFDerivAt
  have hy := ((Real.hasDerivAt_exp u).pow 4).mul
    (hd.comp_hasDerivAt u ((Real.hasDerivAt_exp u).smul_const x))
  convert hy using 1
  unfold velocity
  simp only [Function.comp_apply]
  norm_num
  ring

theorem velocity_even (x : X) : velocity m (-x) = velocity m x := by
  have h := velocity_deriv m (-x) 0
  simp_rw [smul_neg,m.even] at h
  simpa using h.unique (velocity_deriv m x 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem variation {F : X → E} (hF : Continuous F) :
    HasDerivAt (fun h : ℝ => ∫ x, m.φ x • F (Real.exp (-h) • x))
      (∫ x, velocity m x • F x) 0 := by
  let f (h : ℝ) (x : X) := (Real.exp h ^ 4 * m.φ (Real.exp h • x)) • F x
  let v (h : ℝ) (x : X) := (Real.exp h ^ 4 * velocity m (Real.exp h • x)) • F x
  have he (h : ℝ) : ∫ x, f h x = ∫ x, m.φ x • F (Real.exp (-h) • x) := by
    let H (x : X) := m.φ x • F (Real.exp (-h) • x)
    have hdim : Module.finrank ℝ X = 4 := by simp [Coordinates,Module.finrank_pi]
    have he' (x : X) : f h x = Real.exp h ^ 4 • H ((Real.exp (-h))⁻¹ • x) := by
      unfold f H
      rw [smul_inv_smul₀ (Real.exp_pos _).ne',Real.exp_neg,inv_inv,mul_smul]
    simp_rw [he',integral_smul]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume H (Real.exp_pos _).le,hdim,
      smul_smul,← mul_pow,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',one_pow,one_smul]
    simp [H,Real.exp_neg]
  simp_rw [← he]
  let S := Metric.closedBall (0:X) (Real.exp 1 * m.radius)
  have hc : IsCompact S := isCompact_closedBall _ _
  have hm := m.smooth.continuous
  have hv := (velocity_smooth m).continuous
  have hvc : Continuous (fun p : ℝ × X => v p.1 p.2) := by unfold v;fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℝ) 1).prod hc).exists_bound_of_continuousOn
    hvc.continuousOn
  have hh : Integrable (f 0) := by
    have hh : HasCompactSupport (fun x => m.φ x • F x) :=
      (density_support m).smul_right
    simpa [f] using (hm.smul hF).integrable_of_hasCompactSupport hh
  have hb (x : X) (u : ℝ) (hu : u ∈ Metric.ball (0:ℝ) 1) :
      ‖v u x‖ ≤ S.indicator (fun _ => C) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hC (u,x) ⟨Metric.ball_subset_closedBall hu,hx⟩
    rw [indicator_of_not_mem hx]
    have hx' : Real.exp 1*m.radius < ‖x‖ := by simpa [S,Metric.mem_closedBall] using hx
    have hu' : -u ≤ 1 := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hu
      linarith [(abs_lt.mp hu).1]
    have hy : m.radius < ‖Real.exp u • x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,← inv_mul_lt_iff₀ (Real.exp_pos _),
        ← Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu') m.radius_nonneg).trans_lt hx'
    simp [v,velocity_support m _ hy]
  have hi : Integrable (S.indicator (fun _ => C)) :=
    (integrableOn_const.mpr (.inr hc.measure_lt_top)).integrable_indicator hc.isClosed.measurableSet
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := v)
    zero_lt_one (.of_forall fun h => (show Continuous (f h) by unfold f;fun_prop).aestronglyMeasurable)
    hh (show Continuous (v 0) by unfold v;fun_prop).aestronglyMeasurable (.of_forall hb)
    hi (.of_forall fun x u _ => (velocity_deriv m x u).smul_const (F x))).2
  simpa only [v,Real.exp_zero,one_pow,one_smul,one_mul] using hd

theorem velocity_mass : (∫ x, velocity m x) = 0 := by
  have h := variation m (F := fun _ => (1:ℝ)) continuous_const
  simp only [smul_eq_mul,mul_one] at h
  exact h.unique (hasDerivAt_const _ _)

end Critical.TwoLoop.Return
