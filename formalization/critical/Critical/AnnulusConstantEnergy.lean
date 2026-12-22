import Critical.AnnulusConstantPath
import Critical.SpatialTop

/-! The constant-direction response. A scalar mass cap suffices for the
strict lower bound, without any higher moment assumption. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularConstantEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 250000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y z : Contact Ω δ)


local notation "e₀" => torusOperatorMode 1 0



theorem response_le (hs : y.S ≤ 1) (ω : Ω) : ‖y.response ω‖ ≤ 2/δ := by
  have hd := y.pos
  have hb := y.base_pos
  rw [response,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he := ((y.G ω).le_opNorm (e₀)).trans
    (mul_le_mul_of_nonneg_right (y.solve ω).choose_spec.2 (norm_nonneg _))
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] at he
  rw [inv_mul_le_iff₀ hb,← mul_div_assoc,mul_comm y.base]
  exact he.trans (div_le_div_of_nonneg_right (Shield.Spatial.base_bound y hs) hd.le)

theorem response_trial (hz : y.a.ω 0 = 1) (ω : Ω) :
    1+2*y.base*Shield.Alarm.Kernel.constant y.field ω ≤ ‖y.response ω‖^2 := by
  have he := y.scalar_moving hz ω
  have h₁ : (⟪e₀,y.response ω⟫_ℂ).re =
      1 + y.base*Shield.Alarm.Kernel.constant y.field ω := by
    rw [response,inner_smul_right,Complex.re_ofReal_mul,← div_eq_inv_mul,div_eq_iff y.base_pos.ne']
    linarith only [he]
  have h₂ := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (e₀) (y.response ω))
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul,h₁] at h₂
  nlinarith only [h₂,sq_nonneg (‖y.response ω‖-1)]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def responseEnergy := ∫ z, ‖y.response z‖^2 ∂μ

theorem response_square_integrable (hs : y.S ≤ 1) :
    Integrable (fun z => ‖y.response z‖^2) μ := by
  refine (integrable_const ((2/δ)^2)).mono'
    (y.response_meas.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (y.response_le hs z) _

theorem responseEnergy_le (hs : y.S ≤ 1) : y.responseEnergy μ ≤ (2/δ)^2 := by
  refine (integral_mono (y.response_square_integrable μ hs)
    (integrable_const ((2/δ)^2)) (fun z => pow_le_pow_left₀
      (norm_nonneg _) (y.response_le hs z) _)).trans_eq ?_
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem responseEnergy_lower (hs : y.S ≤ 1) (hz : y.a.ω 0 = 1)
    (hc : y.base*|∫ z, Shield.Alarm.Kernel.constant y.field z ∂μ| ≤ 1/4) :
    1/2 ≤ y.responseEnergy μ := by
  have hb := y.base_pos
  have hG : Integrable (fun z => (⟪e₀,y.G z e₀⟫_ℂ).re) μ := by
    have h₀ : Continuous (fun v : UnitTorusL2 => (⟪e₀,v⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_const.inner continuous_id)
    refine (integrable_const (y.S/δ)).mono'
      ((h₀.measurable.comp (y.measurable.apply_continuousLinearMap (e₀))).aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    refine ((y.G z).le_opNorm _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
    exact (y.solve z).choose_spec.2
  have hi : Integrable (Shield.Alarm.Kernel.constant y.field) μ := by
    refine ((hG.sub (integrable_const y.base)).const_mul ((y.base^2)⁻¹)).congr
      (.of_forall fun z => ?_)
    simp only [Pi.sub_apply,y.scalar_moving hz,inv_mul_cancel_left₀ (pow_ne_zero _ hb.ne')]
  have he := integral_mono ((integrable_const (1:ℝ)).add (hi.const_mul (2*y.base)))
    (y.response_square_integrable μ hs) (y.response_trial hz)
  simp only [Pi.add_apply,integral_add (integrable_const (1:ℝ)) (hi.const_mul (2*y.base)),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at he
  unfold responseEnergy
  linarith only [he,hc,mul_le_mul_of_nonneg_left
    (neg_le_abs (∫ z, Shield.Alarm.Kernel.constant y.field z ∂μ)) hb.le]

end Critical.Trajectory.FirstContact.Contact
