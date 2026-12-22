import Critical.AlarmAnchor
import FixedMass.PhysicalCoarsePointTail

/-! The covariance mass and error of diagonal replacement are deduced
from the actual centered heat-tested field on the sample space. -/
noncomputable section
namespace Critical.Shield.Alarm.Kernel
open FixedMass Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)

def constant (V : Z → UnitTorusOperator) (z : Z) :=
  (⟪torusOperatorMode 1 (0 : Grid 4), V z (torusOperatorMode 1 (0 : Grid 4))⟫_ℂ).re

theorem mass : (∫ z, k.relative z) = (ProbabilityTheory.variance (constant V) μ : ℂ) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have he : physicalFullKernelCellPairing ht V 1 univ = constant V := by
    funext w
    have hi : Integrable (physicalHeatSmoothedKernel ht (V w)) ((volume : Measure UnitTorus).prod volume) :=
      (continuous_physicalHeatSmoothedKernel ht _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ,
      ContinuousMap.one_apply,one_mul,constant]
    exact (integral_re hi).trans
      (congrArg Complex.re (integral_physicalHeatSmoothedKernel_eq_constant ht (V w)))
  rw [← he,k.anchor 1 univ MeasurableSet.univ]
  simp only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true,
    ContinuousMap.one_apply,one_mul,Complex.ofReal_one,integral_const,
    measureReal_univ_eq_one,one_smul]

def datum (ψ : C(UnitTorus × UnitTorus, ℝ)) := ∫ x : UnitTorus, ψ (x,x)^2

def weight (k : Kernel μ V ht) (ρ : ℝ) :=
  ∫ z, uvScaledExteriorWeight ρ 8 z * ‖k.relative z‖

theorem replace {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (ψ : C(UnitTorus × UnitTorus, ℝ))
    (hTest : ∀ z : Fin 3 → UnitTorus,
      (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
        A * uvVertexDiameter (Fin.cons 0 z)) :
    ‖(ProbabilityTheory.variance (centeredKernelStatistic μ
      (physicalFullKernelCellPairing ht V ψ univ)) μ : ℂ) -
        (datum ψ : ℂ) * (ProbabilityTheory.variance (constant V) μ : ℂ)‖ ≤ (A*ρ)*k.weight ρ := by
  have hi := (integrable_and_exp_centered_physicalFullKernelCellPairing
    ht V k.meas ψ (μ := μ) (B := k.b) (k.bound.mono fun _ hw x y => hw (x,y))).1
  rw [variance_centeredKernelStatistic hi,k.anchor ψ univ MeasurableSet.univ,← k.mass]
  exact anchoredCoarseCovariance_diagonal_error_of_integrated_test hρ hA ψ hTest k.relative
    k.measurable k.cost_nonneg k.bounded

theorem price {A M r L : ℝ} (p : ℕ) (hL : 0 < L) (hr : 0 < r)
    (hA : 0 ≤ A) (ψ : C(UnitTorus × UnitTorus, ℝ))
    (hTest : ∀ z : Fin 3 → UnitTorus,
      (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
        (A/r) * uvVertexDiameter (Fin.cons 0 z))
    (hw : k.weight (L^(-20:ℝ)*r) ≤ M*(1+Real.log L)^p*L^(-1:ℝ)) :
    ‖(ProbabilityTheory.variance (centeredKernelStatistic μ
      (physicalFullKernelCellPairing ht V ψ univ)) μ : ℂ) -
        (datum ψ : ℂ) * (ProbabilityTheory.variance (constant V) μ : ℂ)‖ ≤
      A*M*(1+Real.log L)^p*L^(-21:ℝ) := by
  have hρ := mul_pos (Real.rpow_pos_of_pos hL (-20:ℝ)) hr
  refine (k.replace hρ (div_nonneg hA hr.le) ψ hTest).trans
    ((mul_le_mul_of_nonneg_left hw (mul_nonneg (div_nonneg hA hr.le) hρ.le)).trans_eq ?_)
  rw [show (-21:ℝ) = -20 + -1 by norm_num,Real.rpow_add hL]
  field_simp
  ring

end Critical.Shield.Alarm.Kernel

