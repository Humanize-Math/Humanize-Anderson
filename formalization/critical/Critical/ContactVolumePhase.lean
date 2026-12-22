import Critical.ContactVolumeRank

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


def physicalVector : UnitTorus → UnitTorusL2 := physicalHeatVector (Force.peeling (-y.s))

theorem physical_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr
      (torusFourierHeat _ (Force.peeling (-y.s)).le f) k =
      (freeHeatSymbol (y.S/16) (frequency k):ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [torusFourierHeat_repr,torusHeatSymbol,freeHeatSymbol,Complex.ofReal_exp]
  congr 2
  change _ = (↑(-(radiusTime (-y.s)/16)*squareSum (periodicFrequency 1 k)) : ℂ)
  push_cast
  ring

include ha in
theorem reduced_cost (f : UnitTorusL2) :
    (∫ x, ‖⟪y.reducedVector x,f⟫_ℂ‖) ≤ (∫ x, ‖⟪y.physicalVector x,f⟫_ℂ‖) := by
  obtain ⟨I,hI,v,hv⟩ := ranks_remainder (3/32) (by norm_num) G hG
  let h := Force.peeling (-y.s)
  let u := torusFourierHeat _ h.le f
  have ht := div_nonneg y.positive.le (by norm_num : (0:ℝ) ≤ 4)
  have he : y.quarterOperator (y.a.shortGreen y.s f) = HeatBudget.propagate v ht u := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold u
    rw [y.reduced_repr,HeatBudget.symbol,y.physical_repr,← mul_assoc,← Complex.ofReal_mul,
      HeatBudget.rate,← hv k,ha]
    have hh : freeHeatSymbol (y.S/4)
        (matrixSymbol G k - (1-8*(3/32))*squareSum (periodicFrequency 1 k)) *
        freeHeatSymbol (y.S/16) (frequency k) = freeHeatSymbol (y.S/4) (matrixSymbol G k) := by
      unfold freeHeatSymbol
      rw [← Real.exp_add]
      congr 1
      change -(y.S/4)*(matrixSymbol G k-(1-8*(3/32))*squareSum (periodicFrequency 1 k))+
        -(y.S/16)*squareSum (periodicFrequency 1 k) = _
      ring
    rw [hh]
    rfl
  have hc : volumeCost (y.quarterOperator (y.a.shortGreen y.s f)) ≤ volumeCost u := by
    rw [he]
    exact HeatBudget.contraction _ _ _
  refine le_trans (le_of_eq ?_) (hc.trans_eq ?_)
  · refine integral_congr_ae ?_
    filter_upwards [y.quarter_inner (y.a.shortGreen y.s f)] with x hx
    rw [reducedVector,y.a.sym_short,hx]
  · refine integral_congr_ae ?_
    filter_upwards [physicalHeat_apply_eventuallyEq_inner h f] with x hx
    exact congrArg norm hx

theorem physical_cont : Continuous y.physicalVector := continuous_physicalHeatVector _

theorem reduced_cont : Continuous y.reducedVector :=
  (y.a.shortGreen y.s).continuous.comp
    ((y.reserved _).continuous.comp (continuous_physicalHeatVector _))

end Critical.Trajectory.FirstContact.Contact
