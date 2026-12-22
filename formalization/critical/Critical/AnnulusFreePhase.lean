import Critical.AnnulusFreeSampling
import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.PhysicalModeLipschitz
import FixedMass.PhysicalCoarseTestPairing

/-! Fourier coefficients of finite translations and their first
differences in the physical normalization. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshPhaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

local notation "E" => torusOperatorFourierBasis 1

theorem character (k : Grid 4) (x : UnitTorus) :
    compactTorusCharacter 1 k x = conj (torusOperatorModeFn 1 k x) := by
  obtain ⟨z,rfl⟩ : ∃ z : Coordinates 4, torusProjection4 1 z = x :=
    ⟨torusRepresentative4 1 x,torusProjection4_representative 1 x⟩
  simp only [compactTorusCharacter_projection,spatialCharacter,Finset.mul_sum,Complex.exp_sum,
    torusOperatorModeFn,torusProjection4,inv_one,one_pow,Complex.ofReal_one,one_mul,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply,← Complex.exp_conj]
  congr 1
  simp only [periodicFrequency,gridPoint,div_one,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_intCast,Complex.ofReal_one,inv_one,map_mul,Complex.conj_ofReal,Complex.conj_I,
    map_ofNat,map_intCast]
  ring

def freq (k : Grid 4) := ∑ i, (periodicFrequency 1 k i)^2

theorem phase (k : Grid 4) (x : UnitTorus) :
    ‖torusOperatorModeFn 1 k x - 1‖ ≤ 4 * Real.sqrt (freq k) * ‖x‖ := by
  have he : torusOperatorModeFn 1 k (0 : UnitTorus) = 1 := by
    simp [torusOperatorModeFn]
  have h := (lipschitzWith_torusOperatorModeFn k).dist_le_mul x 0
  rw [he,dist_zero_right,dist_eq_norm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  change (∑ i, 2 * Real.pi * |(k i : ℝ)|) ≤ _
  rw [show (4:ℝ) * Real.sqrt (freq k) = ∑ _ : Fin 4, Real.sqrt (freq k) by simp]
  apply Finset.sum_le_sum
  intro j _
  rw [← abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity),← abs_mul,
    show 2*Real.pi*(k j : ℝ) = periodicFrequency 1 k j by simp [periodicFrequency,gridPoint]]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f:=fun i => (periodicFrequency 1 k i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

def translate (x : UnitTorus) (u : UnitTorusL2) := torusTranslationIsometry (-x) u
def shift (x : UnitTorus) (u : UnitTorusL2) := translate x u - u

theorem tr_coeff (x : UnitTorus) (u : UnitTorusL2) (k : Grid 4) :
    (E).repr (translate x u) k = torusOperatorModeFn 1 k x * (E).repr u k := by
  let T := torusTranslationIsometry (-x)
  have he : T.symm (E k) = compactTorusCharacter 1 k x • E k := by
    simpa only [T,torusTranslationIsometry_symm,neg_neg,torusOperatorFourierBasis_apply]
      using torusTranslationIsometry_mode x k
  have h := T.inner_map_map (T.symm (E k)) u
  rw [T.apply_symm_apply,he,inner_smul_left,character,starRingEnd_self_apply] at h
  simp only [HilbertBasis.repr_apply_apply]
  exact h

theorem tr_inner (x : UnitTorus) (u v : UnitTorusL2) :
    ⟪torusTranslationIsometry x u,v⟫_ℂ = ⟪u, translate x v⟫_ℂ := by
  have h := (torusTranslationIsometry x).inner_map_map u
    ((torusTranslationIsometry x).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply,torusTranslationIsometry_symm] at h
  exact h

theorem heat_value (t : ℝ) (k : Grid 4) :
    ‖torusHeatSymbol 1 t k‖ = Real.exp (-(t * freq k)) := by
  simp [torusHeatSymbol, Complex.norm_exp,freq,squareSum,← Complex.ofReal_pow]

end Critical.Tangent.FreeSum.Weight
