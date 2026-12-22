import Critical.DecayKernel
import Critical.MaskMomentHeat

/-! A Gaussian row and column envelope for two short heat steps.
The slope is allowed to be of order the inverse of the *current*
scale, uniformly for all earlier insertions. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Screen.CutHeat
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {ψ : C(UnitTorus, ℝ)} {k σ : ℝ}

private theorem heat_compare (hσ : 0 < σ) (hsmall : σ*(4*k)^2 ≤ 1)
    (x y : UnitTorus) :
    H (2*σ) (x,y) * dist x y^2 * Real.exp (4*k*dist x y) ≤
      (512*Real.exp 4*σ) * H (8*σ) (x,y) := by
  have he := compactUnitHeat_weight_le_doubled (β := 4*k)
    (show 0 < 2*σ by positivity) zero_lt_one (x-y)
  simp only [one_pow,mul_one,div_one] at he
  have hd : dist (x-y) 0 = dist x y := by
    rw [← dist_sub_right x y y,sub_self]
  rw [hd,show 2*(2*σ) = 4*σ by ring] at he
  change H (2*σ) (x,y) * Real.exp (4*k*dist x y) ≤
      4*Real.exp (4*σ*(4*k)^2) * H (4*σ) (x,y) at he
  have hl : 4*σ*(4*k)^2 ≤ 4 := by linarith only [hsmall]
  have ht : H (2*σ) (x,y) * Real.exp (4*k*dist x y) ≤
      4*Real.exp 4 * H (4*σ) (x,y) :=
    he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl)
        (by norm_num : (0:ℝ) ≤ 4)) (heat_nonneg (4*σ) (x,y)))
  have hs := Shield.heat_point (show 0 < 4*σ by positivity) (x,y)
  rw [show 2*(4*σ) = 8*σ by ring] at hs
  rw [mul_right_comm (H (2*σ) (x,y)) (dist x y^2)]
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [mul_assoc (4*Real.exp 4) (H (4*σ) (x,y)) (dist x y^2)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*Real.exp 4)).trans_eq
    (by ring)

theorem heat_cost (h : Gauge ψ k) (hσ : 0 < σ) (hsmall : σ*(4*k)^2 ≤ 1)
    {K : UnitTorus × UnitTorus → ℂ} (hm : Measurable K)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (hH : ∀ z, ‖K z‖ ≤ H (2*σ) z) :
    Cost (boundedIntegralKernelOperator hm hb hK) ψ (8*k^2*(512*Real.exp 4*σ)) := by
  have ht : 0 < 8*σ := by positivity
  have hc : Continuous (H (8*σ)) :=
    (uvCompactTorusHeat4_continuous ht).comp (continuous_fst.sub continuous_snd)
  refine kernel h hm hb hK (fun z => 512*Real.exp 4*σ * H (8*σ) z)
    (continuous_const.mul hc) ?_ ?_ ?_
  · intro x y
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hH _) (sq_nonneg _))
      (Real.exp_pos _).le).trans (heat_compare hσ hsmall x y)
  · intro x
    rw [integral_const_mul,row_mass ht,mul_one]
  · intro y
    rw [integral_const_mul,column_mass ht,mul_one]

end Critical.Decay

