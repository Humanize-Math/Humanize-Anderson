import Critical.AlarmFluxMixBilinear
import Critical.AlarmSourceVelocity

/-! The two possible insertions of a scalar mark produce the same
operator on the relative torus, including the zero-mode multiplier. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {V U : Z → UnitTorusOperator}


def leading (a : RealAxis.HeatSymbol) (x : ℝ) (V : Z → UnitTorusOperator) :=
  fun z => connector a x * V z + V z * connector a x

def principal (a : RealAxis.HeatSymbol) (x : ℝ) : UnitTorusOperator :=
  (2:ℂ) • connector a x + ((2 * Mass.factor a x : ℝ):ℂ) • (1:UnitTorusOperator)

omit [MeasurableSpace Z] in
theorem leading_unit (a : RealAxis.HeatSymbol) (x : ℝ) (V : Z → UnitTorusOperator) (z : Z) :
    leading a x V z unitVector =
      connector a x (V z unitVector) + (Mass.factor a x:ℂ) • V z unitVector := by
  simp only [leading,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    Mass.column,map_smul]

theorem SymField.leading_field (h : SymField V) (a : RealAxis.HeatSymbol) (x : ℝ) :
    SymField (leading a x V) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨?_,⟨‖connector a x‖ * B + B * ‖connector a x‖,by positivity,?_⟩,?_⟩
  · simp only [leading_unit]
    exact ((connector a x).measurable.comp h.meas).add
      ((measurable_const (a := (Mass.factor a x:ℂ))).smul h.meas)
  · intro z
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))))
  intro z u v
  simp only [leading,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    inner_add_left,inner_add_right,h.sym,connector_symm]
  exact add_comm _ _

variable (μ : Measure Z)

theorem centered_leading (a : RealAxis.HeatSymbol) (x : ℝ) (V : Z → UnitTorusOperator) (z : Z) :
    centeredColumn μ (leading a x V) z = connector a x (centeredColumn μ V z) +
      (Mass.factor a x:ℂ) • centeredColumn μ V z := by
  have he : Kernel.constant (leading a x V) = fun z =>
      (2*Mass.factor a x) * Kernel.constant V z := by
    funext z
    rw [Kernel.constant,leading_unit,inner_add_right,Mass.row,inner_smul_right,
      Complex.add_re,Complex.re_ofReal_mul,Kernel.constant]
    ring
  simp only [centeredColumn,he,integral_const_mul,leading_unit,map_sub,map_smul,
    Mass.column,Complex.ofReal_mul,Complex.ofReal_ofNat]
  module

private theorem heat_commutes (a : RealAxis.HeatSymbol) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (u : UnitTorusL2) :
    torusFourierHeat t ht (connector a x u) = connector a x (torusFourierHeat t ht u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,repr_connector,repr_connector,torusFourierHeat_repr]
  ring

theorem smooth_leading (a : RealAxis.HeatSymbol) (x y : ℝ) (V : Z → UnitTorusOperator) (z : Z) :
    smoothColumn μ (leading a x V) y z = connector a x (smoothColumn μ V y z) +
      (Mass.factor a x:ℂ) • smoothColumn μ V y z := by
  change torusFourierHeat _ _ (centeredColumn μ _ z) = _
  rw [centered_leading,map_add,map_smul,heat_commutes]
  rfl

theorem auto_leading (a : RealAxis.HeatSymbol) (x : ℝ) (u : UnitTorusL2) :
    ShortTest.correlation (connector a x u + (Mass.factor a x:ℂ) • u) u +
    ShortTest.correlation u (connector a x u + (Mass.factor a x:ℂ) • u) =
      principal a x (auto u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [principal,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,auto,map_add,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,repr_connector,ShortTest.correlation_repr,map_mul,
    Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem pair_leading [IsProbabilityMeasure μ] (a : RealAxis.HeatSymbol)
    (x y : ℝ) (h : SymField V) :
    pairSource μ V (leading a x V) y = principal a x (covariant μ V y) := by
  simp only [covariant,marginal,Complex.ofReal_one,one_smul]
  rw [← (principal a x).integral_comp_comm (h.auto_int μ y)]
  apply integral_congr_ae
  filter_upwards with z
  rw [crossed,smooth_leading,auto_leading]

end Critical.Shield.Alarm.OffBall.Source.Mark
