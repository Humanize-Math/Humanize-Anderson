import Critical.BornIdentity
import Critical.ContactEighthState

/-! The zero mode of the screened field is real. Its complex
centered square is the real variance in the radial evolution. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornMeasureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable

theorem diagonal_int (hc : 0 ≤ C) (hv : ∀ z, ‖y.b.V z‖ ≤ C) (P : ProbabilityMeasure Ω) :
    Integrable (probeValue y.field k) (P : Measure Ω) ∧
    Integrable (fun z => ‖centeredRead P (probeValue y.field k) z‖^2) (P : Measure Ω) := by
  let f := torusOperatorMode 1 k
  let A := C+C*(y.S/δ)*C
  have hm : Measurable (probeValue y.field k) :=
    (innerSL ℂ f).measurable.comp (y.field_meas f)
  have he (z) : ‖probeValue y.field k z‖ ≤ A := by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (y.field_bound hc hv f z) (norm_nonneg f)).trans_eq ?_)
    rw [show ‖f‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one k,one_mul,mul_one]
  let m := ∫ z, probeValue y.field k z ∂(P : Measure Ω)
  refine ⟨(integrable_const A).mono' hm.aestronglyMeasurable (.of_forall he),
    (integrable_const ((A+‖m‖)^2)).mono' ?_ (.of_forall fun z => ?_)⟩
  · exact (hm.sub measurable_const).norm.aestronglyMeasurable.pow 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add_right (he z) _)) _

theorem measured_variance (P : ProbabilityMeasure Ω) :
    (∫ z, ‖centeredRead P (probeValue y.field 0) z‖^2 ∂(P : Measure Ω)) =
      ProbabilityTheory.variance (Shield.Alarm.Kernel.constant y.field) (P : Measure Ω) := by
  apply mul_left_cancel₀ (sq_pos_of_pos y.positive).ne'
  rw [← y.scalar_variance_eq,← integral_const_mul,Contact.scalarVariance]
  apply integral_congr_ae
  filter_upwards with z
  unfold centeredRead probeValue Contact.mean Contact.fieldEntry
  rw [integral_const_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg y.positive.le,
    mul_pow]

theorem measured_mean (P : ProbabilityMeasure Ω) :
    y.S*(∫ z, probeValue y.field 0 z ∂(P : Measure Ω)).re = (y.mean P 0 0).re := by
  unfold Contact.mean Contact.fieldEntry
  rw [integral_const_mul,Complex.re_ofReal_mul]
  rfl

end Critical.Trajectory.FirstContact.Outer
