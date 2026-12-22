import PaperAlignment.CommonPhiTape
import Critical.AnnulusAccept

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
namespace PhiPlane
open Gauge (amplification amplification_nonneg gateRate gateRate_nonneg historyExponent jitterRate
  jitter_nonneg jitter_control)
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z z' : ℕ → Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

open Tangent.Cylindrical
open Gauge.Room (motionBudget motionBudget_eq)
local instance commonPhiCostRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiCostRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise
open Gauge.Room (scale_test test_bound sizeRate sizeRate_nn responseRate responseRate_nn motion_rate)
set_option synthInstance.maxHeartbeats 150000

theorem channels_price (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
      (h : PhiPlane s hₐ w),
      h.toPosition.data.i.ε * φ.radius < 1 / 2 → ∀ j ≤ s.grid.k, ∀ i,
      ‖(h.channels j i).lift‖ ≤ (sizeRate φ + sizeRate m.d.φ) * Real.exp (6*A) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop q.beta)
  have he : Tendsto (fun A : ℝ => Real.exp (-(β*A))*m.d.φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const m.d.φ.radius
  filter_upwards [Gauge.account W φ m B,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (1:ℝ)] with A hc he ha
  intro s w Gₐ hₐ h hi j hj i
  have hb := sizeRate_nn φ
  have hd := sizeRate_nn m.d.φ
  by_cases hu : i.val = 0
  · rw [channels,if_pos hu]
    refine (Channel.lift_bound _).trans ((test_bound h.toPosition.data.i hi).trans ?_)
    rw [div_eq_mul_inv,← one_div,Seed.inv_sq,Position.data,record_length]
    exact mul_le_mul (le_add_of_nonneg_right hd) (Real.exp_le_exp.mpr
      (by linarith only [h.toPosition.hi,ha])) (Real.exp_pos _).le (add_nonneg hb hd)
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

theorem inject_bound {R : ℝ} (hj : 0 ≤ R) (hu : ∀ i, ‖(h.channels j i).lift‖ ≤ R) :
    ‖Channel.inject (h.channels j)‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hj
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Channel.inject,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply]
  exact ((h.channels j i).lift.le_opNorm _).trans
    (mul_le_mul (hu i) (((coord (j+1) i).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (coord_le (j+1) i))) (norm_nonneg _) hj)

def chargeExponent (m : Method q.setup) := Gauge.historyExponent m + 7

def transportPrice (h : PhiPlane a hₐ w) (j : ℕ) (s : ℝ) :=
  (time s / (10*q.setup.δ))^2 * ((motionBudget a:ℝ) * ‖Channel.inject (h.channels j)‖)

theorem charge_price (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ n in atTop, ∀ {a : Gauge W φ m B n} {w : Input} {Gₐ : KineticMatrix}
      {hₐ : matrixCube Gₐ (1/8)} (h : PhiPlane a hₐ w),
      h.toPosition.data.i.ε * φ.radius < 1 / 2 → ∀ j ≤ a.grid.k, ∀ {s : ℝ}, 0 ≤ s →
      h.transportPrice j s ≤ Real.exp (chargeExponent m*n) := by
  let R := sizeRate φ + sizeRate m.d.φ
  have hr : 0 ≤ R := add_nonneg (sizeRate_nn φ) (sizeRate_nn m.d.φ)
  let D := (1/(10*q.setup.δ))^2
  have hd := mul_pos (show (0:ℝ)<10 by norm_num) q.setup.pos
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (D*responseRate m * R)),
    channels_price (W:=W) (B:=B) φ m] with A ha he hq
  intro a w Gₐ hₐ h hc j hj s hs
  have hu : ‖Channel.inject (h.channels j)‖ ≤ R*Real.exp (6*A) :=
    h.inject_bound (mul_nonneg hr (Real.exp_pos _).le) (hq h hc j hj)
  have ht : time s ≤ 1 := by
    rw [time]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) 
  have hd' : (time s/(10*q.setup.δ))^2 ≤ D :=
    pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hd.le) (div_le_div_of_nonneg_right ht hd.le) 2
  refine (mul_le_mul hd' (mul_le_mul (motion_rate a ha) hu (norm_nonneg (Channel.inject (h.channels j)))
      (mul_nonneg (Real.exp_pos _).le (responseRate_nn m))) (by positivity)
    (sq_nonneg _)).trans ?_
  calc
    _ = D * responseRate m * R * Real.exp (historyExponent m*A + 6*A) := by
      rw [Real.exp_add]; ring
    _ ≤ Real.exp A * Real.exp (historyExponent m*A + 6*A) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,chargeExponent]; congr 1; ring

#print axioms charge_price
end PhiPlane
end Critical.Shield.Prescribed
