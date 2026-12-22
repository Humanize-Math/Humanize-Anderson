import PaperAlignment.RealFiniteScalar

/-! Fubini gives both the physical-space formula and absolute convergence. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

def heatBalance (Q : Entries) (x : X) :=
  (∫ t in Ioc 0 1, hot m Q t x) - (∫ t in Ioi 1, cold m Q t x)

theorem heat_balance_integrable (hQ : Q ∈ interior) : Integrable (heatBalance m Q) :=
  (hot_total m hQ).integral_prod_right.sub (cold_total m hQ).integral_prod_right

theorem regular_physical (hQ : Q ∈ interior) :
    regular m Q = lead Q * ∫ x, heatBalance m Q x := by
  have he : (∫ t in Ioc 0 1, traceAt (lo m) Q t) =
      ∫ t in Ioc 0 1, lead Q * ∫ x, hot m Q t x :=
    setIntegral_congr_fun measurableSet_Ioc fun _ ht => hot_trace m hQ ht.1
  have hf : (∫ t in Ioi 1, traceAt (hi m) Q t) =
      ∫ t in Ioi 1, lead Q * ∫ x, cold m Q t x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ ht => cold_trace m hQ (zero_lt_one.trans ht)
  erw [regular,(low_time m le_rfl (interior_cube hQ)).2,
    (high_time m le_rfl (interior_cube hQ)).2,he,hf,
    integral_const_mul,integral_const_mul,
    integral_integral_swap (hot_total m hQ),integral_integral_swap (cold_total m hQ),
    ← mul_sub,← integral_sub (hot_total m hQ).integral_prod_right
      (cold_total m hQ).integral_prod_right]
  all_goals rfl

theorem balance_value (hQ : Q ∈ interior) {x : X} (hx : x ≠ 0) :
    heatBalance m Q x = (blend m).φ x * (2 * Real.log 2 - eulerConstant) -
      ((pair m).φ x + (pair (pair m)).φ x) * Real.log (dualRadius Q x) := by
  have hp := dual_pos hQ hx
  have ha : 0 < dualRadius Q x ^ 2 / 4 := by positivity
  have he (t : ℝ) : cold m Q t x = (blend m).φ x *
      (t⁻¹ - localHeat (dualRadius Q x ^ 2 / 4) t) := by rw [cold,hot,mul_sub]
  unfold heatBalance
  simp_rw [he,hot,integral_const_mul]
  rw [← mul_sub,scalar_finite ha,Real.log_div (by positivity) (by norm_num),
    Real.log_pow,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  simp only [blend,Nat.cast_ofNat]
  ring

def physicalLog (Q : Entries) (x : X) :=
  ((pair m).φ x + (pair (pair m)).φ x) * Real.log (dualRadius Q x)

theorem ne_zero_ae : ∀ᵐ x : X ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

theorem physicalLog_integrable (hQ : Q ∈ interior) : Integrable (physicalLog m Q) := by
  apply (((density_int (blend m)).mul_const (2 * Real.log 2 - eulerConstant)).sub
    (heat_balance_integrable m hQ)).congr
  filter_upwards [ne_zero_ae] with x hx
  rw [Pi.sub_apply,balance_value m hQ hx,sub_sub_cancel]
  rfl

end Critical.TwoLoop.Return.FinitePart
end
