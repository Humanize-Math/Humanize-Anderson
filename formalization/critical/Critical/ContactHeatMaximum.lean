import Critical.ContactQuarterFree
import Critical.StayMaximum

/-! Transferring a uniform spatial bound across an extra quarter
of the anisotropic heat time. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)

include ha in
theorem quarter_heat (f : UnitTorusL2) :
    heatAt G hG (y.S/4) (y.quarterOperator f) = y.a.F y.s f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he : freeHeatSymbol (y.S/4) (y.a.ω k) * freeHeatSymbol (y.S/4) (y.a.ω k) =
      freeHeatSymbol (y.S/2) (y.a.ω k) := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heatAt,torusFourierMultiplier_repr,max_eq_right (div_nonneg y.positive.le (by norm_num)),
    show matrixSymbol G k = y.a.ω k by rw [ha]; rfl,y.quarter_repr,← mul_assoc,
    ← Complex.ofReal_mul,← mul_div_assoc,he]
  rw [F,torusFourierMultiplier_repr]
  rfl

include ha in
theorem contract_quarter (f : UnitTorusL2) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, ‖⟪y.quarterVector x,f⟫_ℂ‖ ≤ A) (z : UnitTorus) :
    ‖⟪y.bridgeVector z,f⟫_ℂ‖ ≤ A := by
  have hm := heat_maximum G hG (y.S/4) (div_nonneg y.positive.le (by norm_num))
    (y.quarterOperator f) hA (by
      filter_upwards [y.quarter_inner f] with x hx
      rw [← hx]
      exact hf x)
  rw [y.quarter_heat hG ha] at hm
  have hc : Continuous y.bridgeVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  have he : (fun x => max ‖⟪y.bridgeVector x,f⟫_ℂ‖ A) =ᵐ[(volume : Measure UnitTorus)]
      (fun _ => A) := by
    filter_upwards [y.bridge_inner f,hm] with x hx hi
    rw [hx,max_eq_right hi]
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq he
    ((hc.inner continuous_const).norm.max continuous_const) continuous_const) z)

end Critical.Trajectory.FirstContact.Contact
