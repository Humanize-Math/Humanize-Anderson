import FixedMass.PhysicalTestedHeatCumulant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative Lipschitz bounds for the literal four-dimensional
Fourier characters on the physical unit torus. -/

open AddCircle Filter Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate NNReal

noncomputable section
namespace FixedMass

local instance physicalModeLipschitz_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem norm_exp_mul_I_sub_one_le (a : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖ ≤ |a| := by
  have hSq : ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * (Real.sin (a/2))^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    have hCos := Real.cos_two_mul (a/2)
    rw [show 2*(a/2) = a by ring] at hCos
    nlinarith only [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq (a/2), hCos]
  have h := Real.abs_sin_le_abs (x := a/2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hBound : 2*|Real.sin (a/2)| ≤ |a| := by linarith
  have hRoot : ‖Complex.exp ((a : ℂ) * Complex.I) - 1‖ ≤ 2 * |Real.sin (a/2)| := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hSq,mul_pow, sq_abs]
    norm_num
  exact hRoot.trans hBound

theorem torusOperatorModeFn_unit_add (k : Grid 4) (x y : UnitTorus) :
    torusOperatorModeFn 1 k (x+y) = torusOperatorModeFn 1 k x * torusOperatorModeFn 1 k y := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,
    fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

private theorem torusOperatorModeFn_unit_projection_eq_exp (k : Grid 4) (a : Coordinates 4) :
    torusOperatorModeFn 1 k (torusProjection4 1 a) =
      Complex.exp (((∑ i, 2 * Real.pi * (k i : ℝ) * a i : ℝ) : ℂ) * Complex.I) := by
  unfold torusOperatorModeFn
  simp only [inv_one,one_pow,Complex.ofReal_one,one_mul,torusProjection4,fourier_coe_apply,div_one]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

def torusOperatorModeLipschitzConstant (k : Grid 4) : ℝ≥0 :=
  ⟨∑ i : Fin 4, 2 * Real.pi * |(k i : ℝ)|, Finset.sum_nonneg fun _ _ ↦ by positivity⟩

theorem lipschitzWith_torusOperatorModeFn (k : Grid 4) :
    LipschitzWith (torusOperatorModeLipschitzConstant k) (torusOperatorModeFn 1 k) := by
  let C := ∑ i : Fin 4, 2 * Real.pi * |(k i : ℝ)|
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let z := x-y
  let b := torusRepresentative4 1 z
  let a (i : Fin 4) := b i - (round (b i) : ℝ)
  have hz (i : Fin 4) : (b i : AddCircle (1 : ℝ)) = z i :=
    congrFun (torusProjection4_representative 1 z) i
  have hRep : torusProjection4 1 a = z := by
    funext i
    have hZero : (↑((round (b i) : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨round (b i), by simp [zsmul_eq_mul]⟩
    change (↑(b i - (round (b i) : ℝ)) : AddCircle (1 : ℝ)) = z i
    rw [AddCircle.coe_sub, hZero, sub_zero, hz]
  have hA (i : Fin 4) : |a i| ≤ ‖z‖ := by
    have h : ‖z i‖ = |a i| := by
      rw [← hz, AddCircle.norm_eq]
      simp [a]
    rw [← h]
    exact norm_le_pi_norm z i
  have hArg : |∑ i, 2 * Real.pi * (k i : ℝ) * a i| ≤ C * ‖z‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (hA i) (by positivity)
  have hAdd := torusOperatorModeFn_unit_add k z y
  rw [show z+y=x by dsimp only [z]; abel] at hAdd
  rw [dist_eq_norm, hAdd, ← sub_one_mul, norm_mul, norm_unitTorusOperatorModeFn, mul_one]
  change ‖torusOperatorModeFn 1 k z - 1‖ ≤ C * dist x y
  rw [← hRep,torusOperatorModeFn_unit_projection_eq_exp]
  exact (norm_exp_mul_I_sub_one_le _).trans (by simpa only [dist_eq_norm,z] using hArg)

theorem exists_lipschitzWith_torusOperatorModeFn (k : Grid 4) :
    ∃ B : ℝ≥0, LipschitzWith B (torusOperatorModeFn 1 k) :=
  ⟨_,lipschitzWith_torusOperatorModeFn k⟩

end FixedMass
