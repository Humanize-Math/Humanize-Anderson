import Critical.DecayCost
import Critical.DecayRadial
import FixedMass.ScreeningCorrectionExponentialMoment

/-! The double commutator is quadratic in the slope of the weight.
An exponential second moment of the kernel suffices, in both variables. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {ψ : C(UnitTorus, ℝ)} {k : ℝ}

private theorem cosh_bound (s : ℝ) :
    Real.cosh s - 1 ≤ s^2*Real.exp |s|/2 := by
  let t := |s|
  have ht : 0 ≤ t := abs_nonneg _
  have hx : 0 ≤ 1-Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hy : 1-Real.exp (-t) ≤ t := by linarith only [Real.add_one_le_exp (-t)]
  have he : Real.cosh s - 1 = (1-Real.exp (-t))^2*Real.exp t/2 := by
    rw [← Real.cosh_abs,Real.cosh_eq]
    change (Real.exp t + Real.exp (-t))/2 - 1 = _
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring
  rw [he,← sq_abs s]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hy 2) (Real.exp_pos _).le) (by norm_num)

private theorem compare (h : Gauge ψ k) (K : UnitTorus × UnitTorus → ℂ)
    (x y : UnitTorus) :
    exponentialKernelMoment K ψ (x,y) ≤
      8*k^2*(‖K (x,y)‖*dist x y^2*Real.exp (4*k*dist x y)) := by
  let s := ψ x - ψ y
  have hh := h.lipschitz x y
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at hs
  have he := (cosh_bound s).trans (div_le_div_of_nonneg_right
    (mul_le_mul hs (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg (K (x,y)))).trans_eq (by ring)

theorem kernel (h : Gauge ψ k) {K : UnitTorus × UnitTorus → ℂ}
    (hm : Measurable K) {B M : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (J : UnitTorus × UnitTorus → ℝ) (hc : Continuous J)
    (hj : ∀ x y, ‖K (x,y)‖*dist x y^2*Real.exp (4*k*dist x y) ≤ J (x,y))
    (hr : ∀ x : UnitTorus, (∫ y : UnitTorus, J (x,y)) ≤ M)
    (ht : ∀ y : UnitTorus, (∫ x : UnitTorus, J (x,y)) ≤ M) :
    Cost (boundedIntegralKernelOperator hm hb hK) ψ (8*k^2*M) := by
  have hq (z : UnitTorus × UnitTorus) :
      exponentialKernelMoment K ψ z ≤ 8*k^2*J z :=
    (compare h K z.1 z.2).trans (mul_le_mul_of_nonneg_left (hj z.1 z.2) (by positivity))
  obtain ⟨D,hd⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_const.mul hc : Continuous (fun z => 8*k^2*J z)).continuousOn
  have hu (z) : exponentialKernelMoment K ψ z ≤ D :=
    (hq z).trans ((Real.le_norm_self _).trans (hd z (Set.mem_univ _)))
  have hi (f : UnitTorus → UnitTorus × UnitTorus) (hf : Continuous f)
      (hmass : (∫ x : UnitTorus, J (f x)) ≤ M) :
      (∫ x : UnitTorus, exponentialKernelMoment K ψ (f x)) ≤ 8*k^2*M := by
    have hg : Continuous (fun x => 8*k^2*J (f x)) := continuous_const.mul (hc.comp hf)
    have hpos (x : UnitTorus) : 0 ≤ exponentialKernelMoment K ψ (f x) := by
      refine mul_nonneg (norm_nonneg _) (sub_nonneg.mpr ?_)
      conv_lhs => rw [← Real.cosh_zero]
      exact Real.cosh_le_cosh.mpr (by rw [abs_zero]; exact abs_nonneg _)
    refine (integral_mono_of_nonneg (.of_forall hpos)
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (.of_forall fun x => hq (f x))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmass (by positivity)
  exact re_kernelDoubleCommutator_le_exponentialMoment ψ hm hb hK hu
    (fun x => hi (fun y => (x,y)) (continuous_const.prodMk continuous_id) (hr x))
    (fun y => hi (fun x => (x,y)) (continuous_id.prodMk continuous_const) (ht y))

theorem free_cost : ∃ β M : ℝ, 0 < β ∧ 0 ≤ M ∧ ∀ {w : ℝ} (hw : 0 < w),
    w ≤ 1 → 2*Real.pi*w ≤ 1 → ∀ {ψ : C(UnitTorus,ℝ)} {k : ℝ}, Gauge ψ k →
      4*k*w ≤ β → Cost (freeCorrection 1 (w^2) zero_lt_one (pow_pos hw 2)) ψ (8*k^2*M) := by
  obtain ⟨β,M,hβ,hM,he⟩ := exists_freeCorrectionKernel_exponential_secondMoment_bound
    (m := 1) zero_lt_one
  refine ⟨β,M,hβ,hM,?_⟩
  intro w hw h₁ hπ ψ k h hk
  let K := freeCorrectionKernel 1 (w^2)
  let J := fun z : UnitTorus × UnitTorus =>
    ‖K z‖*dist z.1 z.2^2*Real.exp (β*(dist z.1 z.2/w))
  have hc : Continuous J :=
    ((continuous_freeCorrectionKernel zero_lt_one (pow_pos hw 2)).norm.mul
      ((continuous_fst.dist continuous_snd).pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.dist continuous_snd).div_const _)))
  rw [freeCorrection_eq_integralKernel zero_lt_one (pow_pos hw 2)]
  refine kernel h _ _ _ J hc ?_ (he hw h₁ hπ).1 (he hw h₁ hπ).2
  intro x y
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity : 0 ≤ ‖K (x,y)‖ * dist x y^2)
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hw).mpr hk)
    (dist_nonneg (x := x) (y := y))).trans_eq (by ring)

end Critical.Decay

