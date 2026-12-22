import PaperAlignment.ShapeSolveAccount
import Critical.AnnulusAccept

/-! The common support bounds are those in the definition of segment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveCoordOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Tangent.Cylindrical Room Channel
open scoped ContinuousMap ScoreNoise
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


local notation "φ₀" => segment φ ψ 0 (And.intro le_rfl zero_le_one)

variable (φ ψ)
theorem shape_channels_rate (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {r : Shape} {s : Gauge W (segment φ ψ r.val r.property) m B A}
      {w : Input} (h : s.Room w), A/2 ≤ -w.1 → ∀ j ≤ s.grid.k, ∀ i,
      ‖(h.channels j i).lift‖ ≤ (sizeRate (φ₀) + sizeRate m.d.φ) * Real.exp (6*A) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop q.beta)
  have he : Tendsto (fun A : ℝ => Real.exp (-(β*A))*m.d.φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const m.d.φ.radius
  filter_upwards [shape_account W φ ψ m B,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*max φ.radius ψ.radius)] with A hc he ha hx
  intro r s w h hL j hj i
  have hi : h.data.i.ε * (segment φ ψ r.val r.property).radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    change max φ.radius ψ.radius < _
    linarith only [hx,hL,Real.add_one_le_exp (-w.1)]
  have hb := sizeRate_nn (φ₀)
  have hd := sizeRate_nn m.d.φ
  by_cases hu : i.val = 0
  · rw [channels,if_pos hu]
    refine (Channel.lift_bound _).trans ((test_bound h.data.i hi).trans ?_)
    rw [div_eq_mul_inv,← one_div,Seed.inv_sq,Room.data,record_length]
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
    ((hc r s).start.trans_eq ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf


theorem shape_coord_small (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {r : Shape} {s : Gauge W (segment φ ψ r.val r.property) m B A}
      {w : Input} (h : s.Room w), A/2 ≤ -w.1 → ∀ n : ℕ, ∀ j ≤ s.grid.k,
      (motionBudget s : ℝ) * ‖h.combined (coord n) j‖ ≤ (β/2)^2 * Shot.speed m A := by
  have hb := sq_pos_of_pos (half_pos q.beta)
  let R := sizeRate (φ₀) + sizeRate m.d.φ
  have hr : 0 ≤ R := add_nonneg (sizeRate_nn (φ₀)) (sizeRate_nn m.d.φ)
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (responseRate m * R / (β/2)^2)),
    shape_channels_rate (W:=W) (B:=B) φ ψ m] with A ha he hq
  intro r s w h hc n j hj
  let π := coord n
  have hp := coord_le n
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



end ShapeGauges
end Critical.Shield.Method.Vary
