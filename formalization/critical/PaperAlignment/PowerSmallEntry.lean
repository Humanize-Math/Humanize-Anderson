import PaperAlignment.PowerSmallPrice
import Critical.SpatialRestartOrbitTerminalTail

/-! The entry used in the conditional estimate is the actual dimensionless heat kernel,
with the cutoff time S/32 used by the physical column estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
open Alarm.OffBall Alarm.OffBall.Source Tangent.Even Board.Green
variable {Y : Type} [MeasurableSpace Y] {β A b C : ℝ} (a : Contact Y β) (p : UnitTorus × UnitTorus)

def entrySize (b : ℝ) (z : Y) : ℝ :=
  b^6 * ‖physicalHeatSmoothedKernel (cold a) (a.field z) p‖

theorem entry_meas (b : ℝ) : Measurable (entrySize a p b) := by
  let v := physicalHeatVector (L:=1) (cold a)
  have hc : Continuous (fun w : UnitTorusL2 => ⟪v p.1,w⟫_ℂ) := continuous_const.inner continuous_id
  exact measurable_const.mul (hc.measurable.comp (a.field_meas (v p.2))).norm

theorem entry_difference {z z' : Y} {D : ℝ} (hb : 0 < b)
    (he : ‖physicalHeatSmoothedKernel (cold a) (a.field z-a.field z') p‖ ≤ D / b^6) :
    entrySize a p b z ≤ entrySize a p b z' + D := by
  have hh : ‖physicalHeatSmoothedKernel (cold a) (a.field z) p -
      physicalHeatSmoothedKernel (cold a) (a.field z') p‖ ≤ D / b^6 := by
    simpa only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right] using he
  rw [le_div_iff₀' (by positivity)] at hh
  unfold entrySize
  have hu := mul_le_mul_of_nonneg_left (norm_sub_norm_le
    (physicalHeatSmoothedKernel (cold a) (a.field z) p)
    (physicalHeatSmoothedKernel (cold a) (a.field z') p)) (pow_nonneg hb.le 6)
  linarith only [hu,hh]

theorem entry_price (D : ℕ) {μ : Measure Y} [IsFiniteMeasure μ] (hC : 0 ≤ C) :
    ∀ᶠ A in atTop, ∀ {b : ℝ}, 0 < b → ∀ (a : Contact Y β) (p : UnitTorus × UnitTorus),
      Bound μ (2*orderAt A) (fun z => physicalHeatSmoothedKernel (cold a) (a.field z) p)
        (Arc.weight b p.1 p.2*(C*Arc.Scale.price A (2*orderAt A)/b^6)) →
      μ.real {z | A^(-1/8:ℝ)/2 < entrySize a p b z} ≤ Real.exp (-greenRate D A*A)/8 := by
  let L : ℝ := 128*((D+36:ℕ):ℝ)
  filter_upwards [Spatial.Quartic.log_cost (by norm_num : (0:ℝ) < 1/8) L 8,
    pressure_price (show 0 ≤ 2*C by positivity),eventually_ge_atTop (1:ℝ)]
    with A h hl ha b hb a p he
  have hp := zero_lt_one.trans_le ha
  have ho := orderAt_pos hp
  have hw : Arc.weight b p.1 p.2 ≤ 1 := by
    unfold Arc.weight physicalNonlinearWeight
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have ht := hl le_rfl (R:=1) zero_le_one (Real.one_le_rpow ha (by norm_num))
  have hc : C * Arc.Scale.price A (2*orderAt A) ≤ A^(-1/8:ℝ)/2 * Real.exp (-1) := by
    have hu := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha
      (by norm_num : (-1/3:ℝ) ≤ -1/8)) (Real.exp_pos (-1)).le
    linarith only [ht,hu]
  refine le_trans (tail (by positivity : 2*orderAt A ≠ 0) (by positivity : 0 < A^(-1/8:ℝ)/2)
    (F:=entrySize a p b) ?_) ?_
  · apply (he.norm.scale (b^6)).mono
    rw [Real.norm_of_nonneg (by positivity),mul_left_comm,mul_div_cancel₀ _ (by positivity)]
    exact (mul_le_of_le_one_left (mul_nonneg hC (Arc.Scale.pos ha _).le) hw).trans hc
  have ht' : greenRate D A*A = 1+L*Real.log A := div_mul_cancel₀ _ hp.ne'
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  refine (mul_le_mul_of_nonneg_left (show 8 ≤ Real.exp 7 by
    linarith only [Real.add_one_le_exp 7]) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp,neg_mul,ht']
  push_cast
  unfold orderAt
  linarith only [h,Nat.le_ceil (A^(1/8:ℝ)),show 0 ≤ A^(1/8:ℝ) by positivity]

theorem entry_fee (D:ℝ) :
    ∀ᶠ A in atTop, localFee D * (A⁻¹)^4 ≤ A^(-1/8:ℝ)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*localFee D)] with A ha hu
  have hp := zero_lt_one.trans_le ha
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha
    (by norm_num : (-1:ℝ) ≤ -1/8)) (show (0:ℝ) ≤ (2:ℝ)⁻¹ by norm_num) |>.trans_eq
    (div_eq_mul_inv _ _).symm)
  rw [Real.rpow_neg_one,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,← one_div,div_div,div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hu hp.le,
    pow_le_pow_right₀ ha (by decide : (2:ℕ) ≤ 4)]

end Critical.Shield.Method.Vary.Gauge.Room
