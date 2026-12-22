import PaperAlignment.FiniteRegular
import PaperAlignment.FiniteFourierTriangle

/-! A power bound uniform in the matrix on a fixed open cube. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

def tailWeight (m : UnitTorusMollifier) (T : ℝ) (z : P) := (1-cap T z.1)*hi m z
def tail (m : UnitTorusMollifier) (T : ℝ) := laplace (hiMeasure T) exponent (tailWeight m T)

theorem tail_order (hT : 1 ≤ T) : Order (hiMeasure T) rad (hi m) 0 (tailWeight m T) := by
  refine ⟨Measurable.aestronglyMeasurable ?_,?_⟩
  · exact (measurable_const.sub ((cap_measurable T).comp measurable_fst)).mul (hi_measurable m)
  filter_upwards [high_positive m hT] with z hz
  have hh := cap_range (zero_lt_one.trans_le hT) hz.1
  rw [tailWeight,Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) hz.2),pow_zero,mul_one]
  exact mul_le_of_le_one_left hz.2 (sub_le_self _ hh.1)

theorem tail_smooth (hT : 1 ≤ T) : ContDiffOn ℝ ∞ (tail m T) cube :=
  (high_budget m hT).smooth (tail_order m hT)

theorem tail_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 1, ∀ n : ℕ, ∀ Q ∈ cube,
      ‖iteratedFDeriv ℝ n (tail m T) Q‖ ≤ loss n * C/T := by
  obtain ⟨C,hC,h⟩ := hi_tail m
  refine ⟨C,hC,?_⟩
  intro T hT n Q hQ
  have he := ((high_budget m hT).every_order (tail_order m hT) n).2 Q hQ
  rw [zero_add] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (h T hT) (loss_nonneg n)).trans_eq
    (by rw [mul_div_assoc]))

end Critical.TwoLoop.Return.FinitePart
