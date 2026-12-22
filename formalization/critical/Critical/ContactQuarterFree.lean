import Critical.ContactQuarterRow

/-! The free term of the reduced-heat field is the half-time
bridge. The resulting equality holds at each pair of endpoints. -/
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

theorem quarter_sym (u v : UnitTorusL2) :
    ⟪y.quarterOperator u,v⟫_ℂ = ⟪u,y.quarterOperator v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (y.quarterOperator u) v,← e.inner_map_map u (y.quarterOperator v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (y.quarterOperator u) k,e v k⟫_ℂ = ⟪e u k,e (y.quarterOperator v) k⟫_ℂ
  simp only [e,y.quarter_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

theorem quarter_identity (f : UnitTorusL2) :
    y.quarterOperator (y.a.shortGreen y.s (y.quarterOperator f)) = y.a.F y.s f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [y.quarter_repr,shortGreen,torusFourierMultiplier_repr,y.quarter_repr,F,
    torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul,
    show time y.s = y.S from rfl,div_mul_cancel₀ _ (cutoffGreenSymbol_pos y.positive (y.a.pos k)).ne',
    ← mul_assoc,← Complex.ofReal_mul,← mul_div_assoc]
  have he : freeHeatSymbol (y.S/4) (y.a.ω k) * freeHeatSymbol (y.S/4) (y.a.ω k) =
      freeHeatSymbol (y.S/2) (y.a.ω k) := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  rfl

theorem quarter_free_row (x : UnitTorus) :
    y.quarterOperator (y.a.shortGreen y.s (y.quarterVector x)) = y.bridgeVector x := by
  apply ext_inner_right ℂ
  intro f
  have he := y.quarter_inner (y.a.shortGreen y.s (y.quarterOperator f))
  rw [y.quarter_identity] at he
  have hc : Continuous y.quarterVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  have hd : Continuous y.bridgeVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  rw [y.quarter_sym,sym_short]
  exact congrFun (Measure.eq_of_ae_eq (he.trans (y.bridge_inner f).symm)
    (hc.inner continuous_const) (hd.inner continuous_const)) x

include ha

theorem quarter_free_pair (x z : UnitTorus) :
    ⟪y.quarterVector x,y.a.shortGreen y.s (y.quarterVector z)⟫_ℂ = bridgeKernel G y.S (x,z) := by
  have he := y.quarter_inner (y.a.shortGreen y.s (y.quarterVector x))
  rw [y.quarter_free_row] at he
  have hc : Continuous y.quarterVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  have hd : Continuous (fun z => conj (bridgeKernel G y.S (x,z))) :=
    Complex.continuous_conj.comp ((bridge_continuous hG y.positive).comp
      (continuous_const.prodMk continuous_id))
  have hj := congrFun (Measure.eq_of_ae_eq (he.trans (y.bridge_ae hG ha x))
    (hc.inner continuous_const) hd) z
  rw [← sym_short,← inner_conj_symm,hj,starRingEnd_self_apply]

end Critical.Trajectory.FirstContact.Contact
