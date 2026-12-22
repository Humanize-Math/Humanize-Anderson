import Critical.StayCorrector
import Critical.Effective
import Critical.TensorMatrix
import FixedMass.DistributionModes

/-!
# Fourier realization of the first-contact corrector

Choose the heat time R² and divide the short Green operator by s².
The kinetic part is s² times the generator of the recorded tensor.
Both correctors are in its domain, without an extra regularity assumption.
-/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass Modes RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

theorem wave_mem (k : Grid 4) : torusOperatorMode 1 k ∈ UnitTorusDomain := by
  have hg := (bareGreen_isDomainInverse 1 zero_lt_one).inDomain (torusOperatorMode 1 k)
  rw [bareGreen_torusOperatorMode] at hg
  have he : 0 < unitGreenMultiplier 1 k := inv_pos.mpr (massiveFrequency_pos zero_lt_one k)
  have h := UnitTorusDomain.smul_mem (unitGreenMultiplier 1 k : ℂ)⁻¹ hg
  rw [smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr he.ne'),one_smul] at h
  exact h

def wave (k : Grid 4) : UnitTorusDomain := ⟨torusOperatorMode 1 k,wave_mem k⟩

theorem wave_coe (k : Grid 4) : (wave k : UnitTorusL2) = torusOperatorMode 1 k := rfl

variable (G : KineticMatrix) (hG : matrixCube G (1/8))

theorem D_wave (k : Grid 4) :
    (matrixHeat G hG).D (wave k) = (matrixSymbol G k:ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [D_repr,wave_coe,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · subst l
    rfl
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

def J (s R : ℝ) : UnitTorusOperator :=
  (((s^2)⁻¹:ℝ):ℂ) • (matrixHeat G hG).shortGreen (-Real.log R)

def P (R : ℝ) : UnitTorusOperator :=
  (matrixHeat G hG).halfHeat (-Real.log R)^2

theorem P_repr (R : ℝ) (x : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (P G hG R x) k =
      (freeHeatSymbol (time (-Real.log R)) (matrixSymbol G k):ℂ) *
        (torusOperatorFourierBasis 1).repr x k := by
  rw [P,sq,ContinuousLinearMap.mul_apply,halfHeat,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul]
  change ((freeHeatSymbol _ (matrixSymbol G k) * freeHeatSymbol _ (matrixSymbol G k) : ℝ):ℂ) *
    (torusOperatorFourierBasis 1).repr x k = _
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 3
  ring

theorem J_repr (s R : ℝ) (x : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (J G hG s R x) k =
      (((s^2)⁻¹ * cutoffGreenSymbol (time (-Real.log R)) (matrixSymbol G k) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr x k := by
  rw [J,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,shortGreen,torusFourierMultiplier_repr,Complex.ofReal_mul,mul_assoc]
  rfl

/-- The free inverse supplies both the value of the generator and its domain. -/
theorem J_value (s R : ℝ) (x : UnitTorusL2) :
    J G hG s R x = (matrixKinetic G hG).G ((((s^2)⁻¹:ℝ):ℂ) • (x-P G hG R x)) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hx : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  rw [J_repr,matrixKinetic,symbolGreen_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,map_sub,lp.coeFn_sub,Pi.sub_apply,P_repr,cutoffGreenSymbol,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,div_eq_mul_inv]
  ring

theorem J_domain (s R : ℝ) (x : UnitTorusL2) : J G hG s R x ∈ UnitTorusDomain := by
  rw [J_value]
  exact (matrixKinetic G hG).inv.inDomain _

variable {s : ℝ} (hs : 0 < s) (R : ℝ)

include hs in
theorem J_green (x : UnitTorusL2) :
    ((s^2:ℝ):ℂ) • (matrixHeat G hG).D ⟨J G hG s R x,J_domain G hG s R x⟩ =
      x-P G hG R x := by
  have he : (matrixHeat G hG).D ⟨J G hG s R x,J_domain G hG s R x⟩ =
      (((s^2)⁻¹:ℝ):ℂ) • (x-P G hG R x) := by
    rw [← matrixKinetic_eq_heat]
    let b := (((s^2)⁻¹:ℝ):ℂ) • (x-P G hG R x)
    have hv : (⟨J G hG s R x,J_domain G hG s R x⟩ : UnitTorusDomain) =
        ⟨(matrixKinetic G hG).G b,(matrixKinetic G hG).inv.inDomain b⟩ :=
      Subtype.ext (J_value G hG s R x)
    rw [hv]
    exact (matrixKinetic G hG).inv.apply_inverse b
  rw [he,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (sq_pos_of_pos hs).ne',
    Complex.ofReal_one,one_smul]

variable (M W : UnitTorusOperator) (k : Grid 4) (μ z : ℝ)
  (hm : M (torusOperatorMode 1 k) = (μ:ℂ) • torusOperatorMode 1 k)

def corrector : Corrector where
  H₀ := ((s^2:ℝ):ℂ) • (matrixHeat G hG).D
  J := J G hG s R
  P := P G hG R
  M := M
  W := W
  u := wave k
  eig0 := s^2 * matrixSymbol G k
  μ := μ
  z := z
  dom := J_domain G hG s R
  green := J_green G hG hs R
  eig := by
    rw [LinearMap.smul_apply,D_wave,wave_coe,smul_smul,Complex.ofReal_mul]
  mean := hm

theorem corrector_H (v : UnitTorusDomain) :
    (corrector G hG hs R M W k μ z hm).H v =
      ((s^2:ℝ):ℂ) • (matrixHeat G hG).D v - M (v:UnitTorusL2) - W (v:UnitTorusL2) :=
  rfl

theorem corrector_H_kinetic (v : UnitTorusDomain) :
    (corrector G hG hs R M W k μ z hm).H v =
      ((s^2:ℝ):ℂ) • (matrixKinetic G hG).D v - M (v:UnitTorusL2) - W (v:UnitTorusL2) := by
  rw [matrixKinetic_eq_heat,corrector_H]

theorem corrector_omega :
    (corrector G hG hs R M W k μ z hm).ω = s^2 * matrixSymbol G k - μ - z := rfl

end Critical.Stay
