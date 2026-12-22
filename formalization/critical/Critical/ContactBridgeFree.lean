import Critical.ContactBridgeVector

/-! The free term of the raw kernel is exactly a single screening
correction. Its off-diagonal bound is independent of the potential. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Decay.MatrixLine
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)

theorem free_bridge :
    y.a.F y.s * y.a.shortGreen y.s * y.a.F y.s = Screen.corr y.a y.S := by
  rw [(outer_legs _ _).1]
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,Screen.corr_repr _ y.positive,F,halfHeat,
    torusFourierMultiplier_repr,torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul]
  have he : freeHeatSymbol (y.S/2) (y.a.ω k) * y.a.bridge y.s k =
      correctionSymbol y.S (y.a.ω k) := by
    change freeHeatSymbol (y.S/2) (y.a.ω k) *
      (freeHeatSymbol (y.S/2) (y.a.ω k) / cutoffGreenSymbol y.S (y.a.ω k)) = _
    rw [← mul_div_assoc,div_eq_iff (cutoffGreenSymbol_pos y.positive (y.a.pos k)).ne',
      mul_comm (correctionSymbol _ _),cutoffGreenSymbol_mul_correctionSymbol y.positive (y.a.pos k)]
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  exact congrArg (fun c : ℝ => (c:ℂ) * (torusOperatorFourierBasis 1).repr f k) he

include ha

theorem free_bridge_row (x : UnitTorus) :
    y.a.F y.s (y.a.shortGreen y.s (y.bridgeVector x)) = corrVector hG y.positive x := by
  apply ext_inner_right ℂ
  intro f
  have he := y.bridge_inner (y.a.shortGreen y.s (y.a.F y.s f))
  have hr : y.a.F y.s (y.a.shortGreen y.s (y.a.F y.s f)) =
      Screen.corr (matrixHeat G hG) y.S f := by
    exact congrArg (fun U : UnitTorusOperator => U f)
      (y.free_bridge.trans (congrArg (fun a => Screen.corr a y.S) ha))
  rw [hr] at he
  have hc : Continuous y.bridgeVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  rw [sym_F,sym_short]
  exact congrFun (Measure.eq_of_ae_eq (he.trans (corrVector_inner hG y.positive f).symm)
    (hc.inner continuous_const) ((corrVector_continuous hG _).inner continuous_const)) x

theorem free_pair (x z : UnitTorus) :
    ⟪y.bridgeVector x,y.a.shortGreen y.s (y.bridgeVector z)⟫_ℂ = convolution G y.S (x,z) := by
  let v := y.a.shortGreen y.s (y.bridgeVector x)
  have he := y.bridge_inner v
  unfold v at he
  rw [y.free_bridge_row hG ha x] at he
  have hc : Continuous y.bridgeVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  have hd : Continuous (fun z => conj (convolution G y.S (x,z))) :=
    Complex.continuous_conj.comp ((continuous_convolution hG y.positive).comp
      (continuous_const.prodMk continuous_id))
  have hj := congrFun (Measure.eq_of_ae_eq (he.trans (corrVector_ae hG y.positive x))
    (hc.inner continuous_const) hd) z
  rw [← sym_short,← inner_conj_symm,hj,starRingEnd_self_apply]

end Critical.Trajectory.FirstContact.Contact
