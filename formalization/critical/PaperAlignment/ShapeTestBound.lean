import PaperAlignment.ShapeFinite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative identification by the characteristic function of
any continuous real linear test, on the comparison scale. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

private theorem scale_test (μ ν : Law) (h : Fourier →L[ℝ] ℝ)
    (f : ℝ → ℝ) (hb : ∀ t, |f t| ≤ 1) (hl : ∀ t s, |f t-f s| ≤ |t-s|) :
    |(∫ x, f (h x) ∂(μ : Measure Fourier)) - ∫ x, f (h x) ∂(ν : Measure Fourier)| ≤
      (1+‖h‖)*Paper.BL.ld μ ν := by
  let c := 1+‖h‖
  have hc : 0 < c := by unfold c;positivity
  have ht : Paper.BL.Test (fun x => f (h x)/c) := by
    constructor
    · intro x
      rw [abs_div,abs_of_pos hc]
      exact (div_le_one hc).mpr ((hb _).trans (le_add_of_nonneg_right (norm_nonneg _)))
    intro x y
    rw [←sub_div,abs_div,abs_of_pos hc,dist_eq_norm]
    apply (div_le_iff₀ hc).mpr
    refine (hl _ _).trans ?_
    rw [←map_sub,←Real.norm_eq_abs,mul_comm]
    exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hs := Paper.BL.test_le μ ν ht
  simp only [integral_div,←sub_div,abs_div,abs_of_pos hc] at hs
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp hs

private theorem sine_diff (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x-y| := by
  rw [Real.sin_sub_sin,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=(x-y)/2))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

private theorem cosine_diff (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2)
    (Real.abs_sin_le_one _)) (Real.abs_sin_le_abs (x:=(x-y)/2)) (abs_nonneg _)
      (by norm_num)).trans_eq ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

def characteristicAt (μ : Law) (h : Fourier →L[ℝ] ℝ) :=
  ∫ x, Complex.exp ((h x : ℂ)*Complex.I) ∂(μ : Measure Fourier)

private theorem test_components (μ : Law) (h : Fourier →L[ℝ] ℝ) :
    (characteristicAt μ h).re = (∫ x, Real.cos (h x) ∂(μ : Measure Fourier)) ∧
    (characteristicAt μ h).im = ∫ x, Real.sin (h x) ∂(μ : Measure Fourier) := by
  have hf : Integrable (fun x => Complex.exp ((h x : ℂ)*Complex.I)) (μ : Measure Fourier) := by
    refine (integrable_const (1:ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
    simp
  constructor
  · have hh := integral_re hf
    change (∫ x, (Complex.exp ((h x : ℂ)*Complex.I)).re ∂(μ : Measure Fourier)) =
      (characteristicAt μ h).re at hh
    simpa only [Complex.exp_ofReal_mul_I_re] using hh.symm
  have hh := integral_im hf
  change (∫ x, (Complex.exp ((h x : ℂ)*Complex.I)).im ∂(μ : Measure Fourier)) =
    (characteristicAt μ h).im at hh
  simpa only [Complex.exp_ofReal_mul_I_im] using hh.symm

theorem characteristic_bound (μ ν : Law) (h : Fourier →L[ℝ] ℝ) :
    ‖characteristicAt μ h - characteristicAt ν h‖ ≤
      2*(1+‖h‖)*Paper.BL.ld μ ν := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,(test_components μ h).1,(test_components μ h).2,
    (test_components ν h).1,(test_components ν h).2,mul_assoc,two_mul]
  exact add_le_add (scale_test μ ν h _ Real.abs_cos_le_one cosine_diff)
    (scale_test μ ν h _ Real.abs_sin_le_one sine_diff)

theorem extracted_characteristic {μ ν : Law} {C c N : ℝ}
    (h : Fourier →L[ℝ] ℝ) (he : Paper.BL.ld μ ν ≤ C*Real.exp (-c*N)) :
    ‖characteristicAt μ h - characteristicAt ν h‖ ≤
      2*C*(1+‖h‖)*Real.exp (-c*N) := by
  exact (characteristic_bound μ ν h).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

end Critical.Shape
end
