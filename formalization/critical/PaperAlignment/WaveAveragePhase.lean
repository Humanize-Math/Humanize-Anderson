import PaperAlignment.WaveAverageProduct

/-! Quadratic gain from combining each character with its conjugate. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {n : ℕ}

def phase (k : WaveIndex n) (x y : UnitTorus) : ℝ :=
  1 - ‖mode (momentum k) x - mode (momentum k) y‖^2 / 2

theorem phase_formula {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (1/2:ℂ) * (z * conj w + conj z * w) = ((1 - ‖z-w‖^2/2 : ℝ):ℂ) := by
  have he (v : ℂ) : ((‖v‖^2:ℝ):ℂ) = conj v * v := by rw [Complex.ofReal_pow,Complex.conj_mul']
  have hs : conj z * z = 1 := by rw [← he,hz]; norm_num
  have ht : conj w * w = 1 := by rw [← he,hw]; norm_num
  rw [Complex.ofReal_sub,Complex.ofReal_div,he,map_sub]
  push_cast
  linear_combination hs/2 + ht/2

theorem test_product (k l : WaveIndex n) (x y : UnitTorus) :
    (∫ z, test (momentum k) (x+z) * test (momentum l) (y+z)) =
      if k=l then (phase k x y:ℂ) else 0 := by
  have h₀ : momentum k + momentum l ≠ 0 :=
    fun h => momentum_opposite k l (eq_neg_of_add_eq_zero_left h)
  have h₁ : -momentum k + -momentum l ≠ 0 := by rw [← neg_add];exact neg_ne_zero.mpr h₀
  rw [test_terms,if_neg h₀,if_neg h₁]
  by_cases he : k = l
  · subst l
    simp only [add_neg_cancel,neg_add_cancel,if_true,mul_one,mul_zero,
      add_zero,zero_add,mode,torusOperatorModeFn_unit_neg]
    exact phase_formula (mode_norm _ _) (mode_norm _ _)
  have h₂ : momentum k + -momentum l ≠ 0 := by
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr (mt momentum_unique he)
  have h₃ : -momentum k + momentum l ≠ 0 := by
    rw [add_comm,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (mt momentum_unique (Ne.symm he))
  simp only [if_neg h₂,if_neg h₃,if_neg he,mul_zero,add_zero]

theorem phase_width (k : WaveIndex n) (x y : UnitTorus) :
    |phase k x y - 1| ≤ (8*Real.pi*(n:ℝ))^2 * dist x y ^ 2 / 2 := by
  have he := (lipschitzWith_torusOperatorModeFn (momentum k)).dist_le_mul x y
  rw [dist_eq_norm] at he
  rw [phase,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity),← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (he.trans (mul_le_mul_of_nonneg_right (momentum_width k) dist_nonneg)) 2) (by norm_num)

end Kernel
end Critical.Waves
end
