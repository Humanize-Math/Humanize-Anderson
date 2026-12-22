import Critical.CubeLift
import FixedMass.ScreeningCorrectionKernel

/-! Gaussian decay of the diagonal coefficients used in the finite
rank approximation, in the coordinates of the unit torus. -/
noncomputable section
namespace Critical.Cube
open FixedMass PAM4D
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

def Decays (A : UnitTorusOperator) (σ C : ℝ) : Prop :=
  ∀ k : Grid 4, ∃ d : ℂ, A (torusOperatorFourierBasis 1 k) =
    d • torusOperatorFourierBasis 1 k ∧ ‖d‖ ≤ C * Real.exp (-σ * frequency k)

private theorem diagonal {A : UnitTorusOperator} {d : Grid 4 → ℂ}
    (h : ∀ u k, (torusOperatorFourierBasis 1).repr (A u) k =
      d k * (torusOperatorFourierBasis 1).repr u k) (k : Grid 4) :
    A (torusOperatorFourierBasis 1 k) = d k • torusOperatorFourierBasis 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [h,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = k
  · rw [hi]
  · rw [HilbertBasis.repr_apply_apply,
      (torusOperatorFourierBasis 1).orthonormal.inner_eq_zero hi,mul_zero,mul_zero]

theorem heat_decay {σ : ℝ} (hσ : 0 < σ) :
    Decays (torusFourierHeat (L := 1) σ hσ.le) σ 1 := by
  intro k
  refine ⟨torusHeatSymbol 1 σ k,diagonal (torusFourierHeat_repr σ hσ.le) k,?_⟩
  rw [torusHeatSymbol,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,one_mul,neg_mul]
  exact le_rfl

theorem corr_decay {t : ℝ} (ht : 0 < t) (a : RealAxis.HeatSymbol) :
    Decays (t • Screen.corr a t) (t/4) 4 := by
  intro k
  let c := correctionSymbol t (a.ω k)
  have he : Screen.corr a t (torusOperatorFourierBasis 1 k) =
      (c:ℂ) • torusOperatorFourierBasis 1 k :=
    diagonal (d := fun i => ↑(correctionSymbol t (a.ω i))) (Screen.corr_repr a ht) k
  refine ⟨((t*c:ℝ):ℂ),?_,?_⟩
  · simp only [ContinuousLinearMap.smul_apply,he,Complex.ofReal_mul,mul_smul,Complex.coe_smul]
  · have hc : 0 < c := correctionSymbol_pos ht (a.pos k)
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_pos ht hc).le]
    have hω : 1+frequency k ≤ 2*a.ω k := a.lower k
    calc
      _ ≤ t*(2/t*freeHeatSymbol (t/2) (a.ω k)) :=
        mul_le_mul_of_nonneg_left (correctionSymbol_le_halfHeat ht (a.pos k)) ht.le
      _ = 2*freeHeatSymbol (t/2) (a.ω k) := by rw [← mul_assoc,mul_div_cancel₀ _ ht.ne']
      _ ≤ _ := by
        apply mul_le_mul (by norm_num : (2:ℝ) ≤ 4) _ (Real.exp_pos _).le (by norm_num)
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left hω ht.le,ht]

theorem angular_bound (k : Grid 4) (i : Fin 4) :
    ‖angular k i‖ ≤ Real.sqrt (frequency k) := by
  have he : angular k i = (gridPoint (2*Real.pi/1) k i:ℂ)*Complex.I := by
    simp only [angular,gridPoint,div_one]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j : Fin 4 => (gridPoint (2*Real.pi/1) k j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

end Critical.Cube

