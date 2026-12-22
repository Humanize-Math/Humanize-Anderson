import Critical.AlarmBridgeSlope
import Critical.RadialCompareIntegral

/-! Identification of the moving measurement with the screened
resolvent on a fixed mass line. This uses the actual reference symbol
and its action on the constant Fourier mode. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace Topology
local instance alarmBridgeInverseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {δ S : ℝ} (y : Contact Z δ)

theorem Contact.mass_identity (Q : ProbabilityMeasure Z) (hz : y.a.ω 0 = 1) :
    arcMean y.a y.b Q (-y.s) =
      y.S * ((y.base⁻¹)^2 * ((∫ z, (⟪zeroMode,y.G z zeroMode⟫_ℂ).re
        ∂(Q : Measure Z)) - y.base)) := by
  let f (z : Z) := (⟪zeroMode,y.G z zeroMode⟫_ℂ).re
  let μ : Measure Z := Q
  have hi : Integrable f μ :=
    Schedule.entry_integrable μ y.measurable (fun z => (y.solve z).choose_spec.2)
  have he (z : Z) : Shield.Alarm.Kernel.constant y.field z = (y.base⁻¹)^2 * (f z-y.base) := by
    have hh : f z-y.base = y.base^2 * Shield.Alarm.Kernel.constant y.field z :=
      y.scalar_moving hz z
    rw [hh,inv_pow,← mul_assoc,inv_mul_cancel₀ (sq_pos_of_pos y.base_pos).ne',one_mul]
  rw [y.arc_scalar]
  unfold Contact.mean
  simp_rw [y.entry_re,he]
  rw [integral_const_mul,integral_complex_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,
    integral_const_mul,integral_sub hi (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul]

structure Slice (Z : Type) [MeasurableSpace Z] (δ S : ℝ) where
  y : ℝ → Contact Z δ
  time : ∀ c, (y c).S = S
  constant : ∀ c, (y c).a.ω 0 = 1
  K : ℝ
  pos : 0 ≤ K
  change : ∀ c d z (u : UnitTorusDomain),
    ‖(y d).T z u - (y c).T z u‖ ≤ K * |d-c| * ‖(u : UnitTorusL2)‖

namespace Slice
variable (b : Slice Z δ S)

def response : Chart.Response (fun c => (b.y c).T) where
  R c := (b.y c).G
  measurable c := (b.y c).measurable
  inverse c := (b.y c).inverse
  symmetric := by
    intro c z x y
    rw [Contact.T,screened_apply,screened_apply,inner_add_left,inner_add_right,
      (b.y c).b.symmetric,(b.y c).a.sym_L]
  B := S/δ
  positive := div_nonneg (((b.y 0).positive.trans_eq (b.time 0)).le) (b.y 0).pos.le
  bound := fun c z => ((b.y c).solve z).choose_spec.2.trans_eq (by rw [b.time])
  L := b.K
  nonneg := b.pos
  change := b.change

theorem scalar (Q : ProbabilityMeasure Z) (c : ℝ) :
    arcMean (b.y c).a (b.y c).b Q (-(b.y c).s) =
      S*b.response.mean (Q : Measure Z) (cutoffGreenSymbol S 1) c := by
  rw [(b.y c).mass_identity Q (b.constant c),Contact.base,b.time]
  rfl

end Slice
end Critical.Trajectory.FirstContact

