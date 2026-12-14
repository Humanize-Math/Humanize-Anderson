import PAM4D.BoundedKernelFamily
import PAM4D.TorusDysonOperator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Strong measurability and Laplace integrability of the actual
positive-time torus Dyson operators. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
variable {U : PAMTorus L → ℂ} (hU : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M)

def compactTorusDysonOperatorPositive (t : ℝ) : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  if ht : 0 < t then compactTorusDysonOperator hU hM hUM ht else 0

set_option synthInstance.maxHeartbeats 100000 in
theorem compactTorusDysonOperatorPositive_stronglyMeasurable :
    StronglyMeasurable (fun t => compactTorusDysonOperatorPositive hU hM hUM t) := by
  let μ : Measure (PAMTorus L) := volume
  letI : MeasurableSpace.CountablyGenerated (PAMTorus L) := BorelSpace.countablyGenerated
  letI : MeasureTheory.IsSeparable (μ.prod μ) := inferInstance
  let K (z : ℝ × PAMTorus L × PAMTorus L) :=
    if 0 < z.1 then compactTorusDysonKernel U z.1 z.2 else 0
  have hK : Measurable K := compactTorusDysonKernelPositive_joint_measurable hU hM hUM
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  let B (t : ℝ) := (C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)) * Real.exp (M*t)
  have hB₀ (t : ℝ) : 0 ≤ B t := by dsimp [B]; positivity
  have hBound (t : ℝ) (z : PAMTorus L × PAMTorus L) : ‖K (t,z)‖ ≤ B t := by
    change ‖if 0 < t then compactTorusDysonKernel U t z else 0‖ ≤ _
    split_ifs with ht
    · exact (compactTorusDysonKernel_norm_bound U hM hUM ht z).trans
        (mul_le_mul_of_nonneg_right (hHeat (Fact.out : 0 < L) ht _) (Real.exp_nonneg _))
    · simpa only [norm_zero] using hB₀ t
  have hm (t : ℝ) : Measurable (fun z : PAMTorus L × PAMTorus L => K (t,z)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  let T (t : ℝ) := boundedIntegralKernelOperator (μ := μ) (hm t) (hB₀ t) (hBound t)
  have hTS : StronglyMeasurable T :=
    stronglyMeasurable_boundedIntegralKernelOperator_family (μ := μ) hK hB₀ hBound
  have hEq : (fun t => compactTorusDysonOperatorPositive hU hM hUM t) = T := by
    funext t
    unfold compactTorusDysonOperatorPositive
    split_ifs with ht
    · ext f : 1
      apply Lp.ext
      filter_upwards [compactTorusDysonOperator_coe hU hM hUM ht f,
        boundedIntegralKernelOperator_coe (hm t) (hB₀ t) (hBound t) f] with x hx hTx
      rw [hx, show T t f x = _ from hTx]
      simp only [boundedIntegralKernelFn, K, if_pos ht]
    · ext f : 1
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℂ 2 μ,
        boundedIntegralKernelOperator_coe (hm t) (hB₀ t) (hBound t) f] with x hx hTx
      change (0 : PhysicalTorusL2 L) x = T t f x
      rw [show (0 : PhysicalTorusL2 L) x = 0 from hx, show T t f x = _ from hTx]
      simp only [boundedIntegralKernelFn, K, if_neg ht, zero_mul, integral_zero]
  rwa [hEq]

/-- The literal operator Laplace transform exists to the right of the
bounded potential's exponential growth line. -/
theorem compactTorusDysonOperator_laplace_integrable (m : ℂ) (hm : M < m.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-m * (t : ℂ)) • compactTorusDysonOperatorPositive hU hM hUM t)
      (Ioi 0) := by
  have hExp : IntegrableOn (fun t : ℝ => Real.exp ((M-m.re)*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (sub_neg.mpr hm) 0
  have hSm₀ : StronglyMeasurable (fun t : ℝ => Complex.exp (-m * (t : ℂ))) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).stronglyMeasurable
  have hSm := hSm₀.smul (compactTorusDysonOperatorPositive_stronglyMeasurable hU hM hUM)
  refine hExp.mono' (f := fun t : ℝ => Complex.exp (-m * (t : ℂ)) •
    compactTorusDysonOperatorPositive hU hM hUM t) hSm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with t ht
  have ht₀ : 0 < t := ht
  calc
    _ ≤ ‖Complex.exp (-m * (t : ℂ))‖ * ‖compactTorusDysonOperatorPositive hU hM hUM t‖ := norm_smul_le _ _
    _ ≤ ‖Complex.exp (-m * (t : ℂ))‖ * Real.exp (M*t) := by
      rw [compactTorusDysonOperatorPositive, dif_pos ht₀]
      exact mul_le_mul_of_nonneg_left (compactTorusDysonOperator_norm_le hU hM hUM ht₀) (norm_nonneg _)
    _ = _ := by
      simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, ← Real.exp_add]
      congr 1
      ring

end PAM4D
