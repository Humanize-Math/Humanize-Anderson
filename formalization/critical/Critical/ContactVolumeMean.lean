import Critical.ContactVolumePair

/-! The effective operator can be tested using the isotropic
heat vectors of the physical cumulant estimates. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

open Shield.Alarm.Mass
variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)



open Stay.Source.EndpointKernel HeatBudget Shield.Alarm.Mass.Force
variable (Q : ProbabilityMeasure Ω)
local notation "μ" => (Q : Measure Ω)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


def fullVector (z : UnitTorus) := y.a.shortGreen y.s (y.bridgeVector z)

theorem full_cont : Continuous y.fullVector :=
  (y.a.shortGreen y.s).continuous.comp
    ((y.reserved _).continuous.comp (continuous_physicalHeatVector _))

theorem full_field (z : Ω) (x v : UnitTorus) :
    y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4) z (x,v) =
      (y.S:ℂ) * ⟪y.fullVector x,y.field z (y.fullVector v)⟫_ℂ := by
  have he : y.G z - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field z * y.a.shortGreen y.s :=
    screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)
  rw [y.raw_sandwich,he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← y.a.sym_short]
  rfl

include ha

theorem full_cost (f : UnitTorusL2) :
    (∫ x, ‖⟪y.fullVector x,f⟫_ℂ‖) ≤ ∫ x, ‖⟪y.reducedVector x,f⟫_ℂ‖ := by
  obtain ⟨I,hI,v,hv⟩ := matrix_ranks G hG
  let g := y.a.shortGreen y.s f
  have ht := div_nonneg y.positive.le (by norm_num : (0:ℝ) ≤ 4)
  have he : y.a.F y.s g = HeatBudget.propagate v ht (y.quarterOperator g) := by
    rw [← y.quarter_heat hG ha]
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [HeatBudget.symbol,heatAt,torusFourierMultiplier_repr,max_eq_right ht,hv]
    rfl
  have hc : volumeCost (y.a.F y.s g) ≤ volumeCost (y.quarterOperator g) := by
    rw [he]
    exact HeatBudget.contraction _ _ _
  refine le_trans (le_of_eq ?_) (hc.trans_eq ?_)
  · refine integral_congr_ae ?_
    filter_upwards [y.bridge_inner g] with x hx
    rw [fullVector,y.a.sym_short,← hx]
  · refine integral_congr_ae ?_
    filter_upwards [y.quarter_inner g] with x hx
    rw [reducedVector,y.a.sym_short,← hx]

theorem physical_mean (h : Controlled y.field) :
    (∫ z, ‖y.kernelAverage Q (by norm_num : (0:ℝ) ≤ 1/4) z‖ ∂ρ) ≤
      y.S * ∫ z, ‖tensor (I := Fin 1) μ y.field (-y.s) z‖ := by
  have he (z : Edge) : y.kernelAverage Q (by norm_num : (0:ℝ) ≤ 1/4) z =
      (y.S:ℂ)*(∫ w, sample y.field y.fullVector z w ∂μ) := by
    rcases z with ⟨x,v⟩
    simp only [kernelAverage,y.full_field,HeatBudget.sample,HeatBudget.probe,integral_const_mul]
  simp_rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
  rw [integral_const_mul,← first_eq]
  exact mul_le_mul_of_nonneg_left (h.mean μ y.full_cont y.physical_cont
    (fun f => (y.full_cost hG ha f).trans (y.reduced_cost hG ha f))) y.positive.le

end Critical.Trajectory.FirstContact.Contact
