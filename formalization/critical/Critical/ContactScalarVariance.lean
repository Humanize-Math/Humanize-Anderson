import Critical.ContactSignedMass
import Critical.ContactArcFlow
import Critical.AlarmDiagonal

/-! Identification with the real scalar variance used in the
evolution equation. The factor S² is the fourth power of the
observation radius. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Shield.Alarm ProbabilityTheory
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω)

theorem field_symmetric (ω : Ω) (u v : UnitTorusL2) :
    ⟪y.field ω u,v⟫_ℂ = ⟪u,y.field ω v⟫_ℂ := by
  simp only [field,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
    y.b.symm,y.a.sym_screen y.s y.b y.G y.inverse]

theorem entry_re (ω : Ω) :
    y.fieldEntry 0 0 ω = (y.S:ℂ) * (Kernel.constant y.field ω : ℂ) := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  have he : conj ⟪e,y.field ω e⟫_ℂ = ⟪e,y.field ω e⟫_ℂ := by
    rw [inner_conj_symm,y.field_symmetric]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  unfold fieldEntry Kernel.constant
  congr 1
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact show (⟪e,y.field ω e⟫_ℂ).im = 0 by linarith

theorem scalar_variance_eq :
    y.scalarVariance Q =
      y.S^2 * variance (Kernel.constant y.field) (Q : Measure Ω) := by
  let f := Kernel.constant y.field
  have hm : Measurable f := by
    have hh := Complex.continuous_re.measurable.comp y.arc_meas
    change Measurable (fun ω => (arcEntry y.a y.b (-y.s) ω).re) at hh
    simp only [arcEntry,y.arc_field] at hh
    exact hh
  have he : y.mean Q 0 0 = (y.S:ℂ) * (↑(∫ ω, f ω ∂(Q : Measure Ω)) : ℂ) := by
    unfold mean
    simp_rw [y.entry_re]
    rw [integral_const_mul,integral_complex_ofReal]
  rw [variance_eq_integral hm.aemeasurable,← integral_const_mul,scalarVariance]
  apply integral_congr_ae
  filter_upwards with ω
  rw [y.entry_re,he,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg y.positive.le,mul_pow,Real.norm_eq_abs,sq_abs]

end Critical.Trajectory.FirstContact.Contact
