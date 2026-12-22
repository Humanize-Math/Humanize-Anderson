import PaperAlignment.CommonPhiError
import Critical.AlarmMassTrace
import Critical.MaskSymbolKernel

/-! A continuous density for the projected anisotropic Gaussian.
The identity is proved against all continuous functions. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiDensityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

open Submodule Symbol
open private kernel_integral_apply unitKernelBasis_repr_apply from Critical.MaskSymbolKernel

def density (G : KineticMatrix) (σ : ℝ) (z : UnitTorus) :=
  Symbol.kernel (symbol G σ) (0,z)

theorem summable (hG : matrixCube G (1/8)) (hσ : 0 < σ) :
    Summable (fun k => ‖symbol G σ k‖) := by
  refine ((Alarm.Mass.heat_summable hσ (matrixHeat G hG)).mul_left (Real.exp σ)).congr ?_
  intro k
  rw [symbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,freeHeatSymbol,
    ← Real.exp_add]
  change Real.exp (σ + -σ*matrixSymbol G k) = _
  congr 1
  ring

theorem density_continuous (hG : matrixCube G (1/8)) (hσ : 0 < σ) :
    Continuous (density G σ) :=
  (Symbol.continuous_kernel (summable hG hσ)).comp
    (continuous_const.prodMk continuous_id)

theorem density_mode (hG : matrixCube G (1/8)) (hσ : 0 < σ) (k : Grid 4) :
    (∫ z, density G σ z * torusFourierMonomial (L:=1) k z) = symbol G σ k := by
  let e := torusOperatorFourierBasis 1
  have he : ⇑(e k) =ᵐ[(volume : Measure UnitTorus)] torusOperatorModeFn 1 k := by
    rw [show e k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k]
    exact torusOperatorMode_coe k
  refine (integral_congr_ae (g:=fun z => Symbol.kernel (symbol G σ) (0,z) * e k z) ?_).trans ?_
  · filter_upwards [he] with z hz
    rw [hz,density]
    simp [torusOperatorModeFn,torusFourierMonomial]
  rw [kernel_integral_apply (summable hG hσ),tsum_eq_single k]
  · rw [show (torusOperatorFourierBasis 1).repr (e k) k = 1 from
        (unitKernelBasis_repr_apply k k).trans (if_pos rfl)]
    simp [torusOperatorModeFn]
  intro j hj
  rw [show (torusOperatorFourierBasis 1).repr (e k) j = 0 from
    (unitKernelBasis_repr_apply k j).trans (if_neg hj),mul_zero]

theorem projected_mode (x : X) (k : Grid 4) :
    torusFourierMonomial (L:=1) k (-torusProjection4 1 x) = mode k x := by
  simp only [mode,torusFourierMonomial,ContinuousMap.coe_mk,Pi.neg_apply,torusOperatorModeFn,
    inv_one,one_pow,Complex.ofReal_one,one_mul,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [fourier_apply,smul_neg,fourier_neg']

#print axioms density_mode
end Critical.Shield.Prescribed.Phi
