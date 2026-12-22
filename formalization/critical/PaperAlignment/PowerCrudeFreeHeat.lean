import Critical.AnnulusFreeIdentity
import Critical.AnnulusEvenExcess
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory RealAxis Trajectory.FirstContact
open FreeSum.Weight
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance pcFreeHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β) {r : ℝ}
  (h : 2*b.S ≤ r^2) (hu : r^2 ≤ 1) (hs : a.S = r^2) (ha : a.a = b.a)

include h hu hs ha in
theorem carry_norm (T : UnitTorusOperator) : ‖carry a b T‖ ≤ 16*‖T‖ := by
  let R := rescale b.positive h hu a.a
  have he : R = ((b.base/a.base:ℝ):ℂ) • bridge a b :=
    ContinuousLinearMap.ext (rescale_bridge a b h hu hs ha)
  have hc : carry a b T = R * T * R := by
    rw [he,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_smul,carry,Complex.ofReal_pow,sq]
  have hr : ‖R‖ ≤ 4 := rescale_norm b.positive h hu a.a
  rw [hc]
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) hr
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

include h hu hs ha in
theorem free_entry_norm (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    ‖report a.positive (carry a b T) x‖ ≤ (16*report_bound.choose)*‖T‖ := by
  have hp := report_bound.choose_spec.1
  refine (report_bound.choose_spec.2 a.positive (hs.le.trans hu) _ _).trans ?_
  exact (mul_le_mul (mul_le_of_le_one_right hp (hs.le.trans hu))
    (carry_norm a b h hu hs ha T) (norm_nonneg _) hp).trans_eq (by ring)
end Critical.Tangent.Reading
end
