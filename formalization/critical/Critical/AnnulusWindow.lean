import Critical.AnnulusCombined

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem scale_test {ε : ℝ} (hε : 0 < ε) (hc : ε * φ.radius < 1 / 2) :
    ‖tests φ hε‖ ≤ sizeRate φ / ε^2 := by
  apply (ContinuousMap.norm_le _ (div_nonneg (sizeRate_nn _) (sq_nonneg _))).mpr
  intro y
  let hmeas := realMollifierDilation4_measurable ε φ.smooth.continuous.measurable
  let hsupp := realMollifierDilation4_support hε φ.support
  let hbnd := realMollifierDilation4_abs_bound hε φ.bounded
  have hr := mul_nonneg hε.le φ.radius_nonneg
  have hb : 0 ≤ φ.bound := (abs_nonneg _).trans (φ.bounded 0)
  have hp := hε
  refine (periodicMollifierNoiseTest_norm_eq le_rfl hr hmeas hsupp hbnd hc y).trans_le ?_
  refine (euclideanMollifierNoiseTest_norm_le hmeas hr
    (div_nonneg hb (pow_nonneg hp.le 4)) hsupp hbnd 0).trans_eq ?_
  unfold sizeRate
  field_simp
  ring


theorem channels_rate (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ j ≤ s.grid.k, ∀ i,
      ‖(h.channels j i).lift‖ ≤ (sizeRate φ + sizeRate m.d.φ) * Real.exp (6*A) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop q.beta)
  have he : Tendsto (fun A : ℝ => Real.exp (-(β*A))*m.d.φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const m.d.φ.radius
  filter_upwards [account W φ m B,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (1:ℝ)] with A hc he ha
  intro s w h hi j hj i
  have hb := sizeRate_nn φ
  have hd := sizeRate_nn m.d.φ
  by_cases hu : i.val = 0
  · rw [channels,if_pos hu]
    refine (Channel.lift_bound _).trans ((test_bound h.data.i hi).trans ?_)
    rw [div_eq_mul_inv,← one_div,Seed.inv_sq,data,record_length]
    exact mul_le_mul (le_add_of_nonneg_right hd) (Real.exp_le_exp.mpr
      (by linarith only [h.hi,ha])) (Real.exp_pos _).le (add_nonneg hb hd)
  rw [channels,if_neg hu]
  have hid : i.val ≤ s.grid.k := (Nat.le_of_lt_succ i.isLt).trans hj
  have hs : Real.sqrt (s.grid.t i) ≤ Real.exp (-(β*A)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,(s.grid.last _ hid).trans_eq ?_⟩
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hs' : Real.sqrt (s.grid.t i)*m.d.φ.radius < 1/2 :=
    (mul_le_mul_of_nonneg_right hs m.d.φ.radius_nonneg).trans_lt he
  refine (Channel.lift_bound _).trans
    ((scale_test (Real.sqrt_pos.mpr (s.grid.pos _)) hs').trans ?_)
  rw [Real.sq_sqrt (s.grid.pos _).le,← mul_one_div]
  refine mul_le_mul (le_add_of_nonneg_left hb) ?_ (by have := s.grid.pos (i:ℕ);positivity)
    (add_nonneg hb hd)
  refine (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hid)).trans
    ((hc s).start.trans_eq ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem combined_small (φ : UnitTorusMollifier) (m : Method q.setup)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ π : ℕ → H →L[ℝ] RealTorusL2,
      (∀ i, ‖π i‖ ≤ 1) → ∀ j ≤ s.grid.k,
      (motionBudget s : ℝ) * ‖h.combined π j‖ ≤ (β/2)^2 * Shot.speed m A := by
  have hb := sq_pos_of_pos (half_pos q.beta)
  let R := sizeRate φ + sizeRate m.d.φ
  have hr : 0 ≤ R := add_nonneg (sizeRate_nn φ) (sizeRate_nn m.d.φ)
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (responseRate m * R / (β/2)^2)),
    channels_rate (W:=W) (B:=B) φ m] with A ha he hq
  intro s w h hc π hp j hj
  have hu : ‖h.combined π j‖ ≤ R*Real.exp (6*A) :=
    h.combined_bound j π hp (mul_nonneg hr (Real.exp_pos _).le) (hq h hc j hj)
  refine (mul_le_mul (motion_rate s ha) hu (norm_nonneg (h.combined π j))
    (mul_nonneg (Real.exp_pos _).le (responseRate_nn m))).trans ?_
  calc
    _ = responseRate m * R * Real.exp (historyExponent m*A + 6*A) := by
      rw [Real.exp_add];ring
    _ ≤ Real.exp A * (β/2)^2 * Real.exp (historyExponent m*A + 6*A) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp he) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm _ ((β/2)^2),mul_assoc,← Real.exp_add,Shot.speed]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [ha])) hb.le

end Room
end Gauge
end Critical.Shield.Method.Vary
