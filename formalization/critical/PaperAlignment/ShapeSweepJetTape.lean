import PaperAlignment.ShapeSweepJetReady
import Critical.AnnulusRawGrid

/-! Uniform bounds for the true noise channels over the entire mollifier
segment. The support and supremum bounds are common to all its members. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetTape : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

open Room Tangent.Cylindrical
open scoped ContinuousMap
local instance sweepTapeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def jointRate (φ ψ : UnitTorusMollifier) (m : Method q.setup) :=
  sizeRate (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) + sizeRate m.d.φ

structure TapeReady (F : ShapeGauges W φ ψ m B A) : Prop extends Prepared F where
  length' : 2*max φ.radius ψ.radius ≤ A/2
  radius : Real.exp (-(β*A))*m.d.φ.radius < 1/2
  rate : responseRate m * jointRate φ ψ m / (β/2)^2 ≤ Real.exp A

theorem tape_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ F : ShapeGauges W φ ψ m B A, TapeReady F := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop q.beta)
  have he : Tendsto (fun A : ℝ => Real.exp (-(β*A))*m.d.φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const m.d.φ.radius
  filter_upwards [prepared W φ ψ m B hb,eventually_ge_atTop (4*max φ.radius ψ.radius),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop
      (responseRate m * jointRate φ ψ m / (β/2)^2))] with A hp ha he hr F
  exact ⟨hp F,by linarith only [ha],he,hr⟩

namespace TapeReady
variable (r : TapeReady F)
include r

theorem support (h : (F.pinned r₀).Room w) (hl : A/2 ≤ -w.1) :
    h.data.i.ε * (segment φ ψ r₀.val r₀.property).radius < 1/2 := by
  have hp := h.data.i.positive
  have hi : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have he : Real.exp h.data.i.length = 1/h.data.i.ε := Real.exp_log (one_div_pos.mpr hp)
  have hm : 2*max φ.radius ψ.radius < 1/h.data.i.ε := by
    rw [← he]
    linarith only [Real.add_one_le_exp h.data.i.length,r.length',hl,hi]
  change h.data.i.ε * max φ.radius ψ.radius < 1/2
  linarith only [(lt_div_iff₀ hp).mp hm]

theorem channels (h : (F.pinned r₀).Room w) (hl : A/2 ≤ -w.1) (j : ℕ) (hj : j ≤ (F.pinned r₀).grid.k) :
    ∀ i, ‖(h.channels j i).lift‖ ≤ jointRate φ ψ m * Real.exp (6*A) := by
  have hi := r.support h hl
  have hc : 1/(F.pinned r₀).startTime ≤ Real.exp (2*A)^3 := r.large.account.start
  have ha : 1 ≤ A := by linarith only [r.length]
  have he := r.radius
  change ∀ i, ‖(h.channels j i).lift‖ ≤
    (sizeRate (segment φ ψ r₀.val r₀.property) + sizeRate m.d.φ) * Real.exp (6*A)
  intro i
  have hb := sizeRate_nn (segment φ ψ r₀.val r₀.property)
  have hd := sizeRate_nn m.d.φ
  by_cases hu : i.val = 0
  · rw [Room.channels,if_pos hu]
    refine (Channel.lift_bound _).trans ((test_bound h.data.i hi).trans ?_)
    rw [div_eq_mul_inv,← one_div,Seed.inv_sq,Room.data,record_length]
    exact mul_le_mul (le_add_of_nonneg_right hd) (Real.exp_le_exp.mpr
      (by linarith only [h.hi,ha])) (Real.exp_pos _).le (add_nonneg hb hd)
  rw [Room.channels,if_neg hu]
  have hid : i.val ≤ (F.pinned r₀).grid.k := (Nat.le_of_lt_succ i.isLt).trans hj
  have hs : Real.sqrt ((F.pinned r₀).grid.t i) ≤ Real.exp (-(β*A)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,((F.pinned r₀).grid.last _ hid).trans_eq ?_⟩
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hs' : Real.sqrt ((F.pinned r₀).grid.t i)*m.d.φ.radius < 1/2 :=
    (mul_le_mul_of_nonneg_right hs m.d.φ.radius_nonneg).trans_lt he
  refine (Channel.lift_bound _).trans
    ((scale_test (Real.sqrt_pos.mpr ((F.pinned r₀).grid.pos _)) hs').trans ?_)
  rw [Real.sq_sqrt ((F.pinned r₀).grid.pos _).le,← mul_one_div]
  refine mul_le_mul (le_add_of_nonneg_left hb) ?_ (by have := (F.pinned r₀).grid.pos (i:ℕ);positivity)
    (add_nonneg hb hd)
  refine (one_div_le_one_div_of_le (F.pinned r₀).startTime_pos ((F.pinned r₀).grid.first _ hid)).trans
    (hc.trans_eq ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem combined {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : (F.pinned r₀).Room w) (hl : A/2 ≤ -w.1) (π : ℕ → H →L[ℝ] RealTorusL2)
    (hp : ∀ i, ‖π i‖ ≤ 1) (j : ℕ) (hj : j ≤ (F.pinned r₀).grid.k) :
    (motionBudget (F.pinned r₀) : ℝ) * ‖h.combined π j‖ ≤ (β/2)^2 * Shot.speed m A := by
  have hb := sq_pos_of_pos (half_pos q.beta)
  let R := jointRate φ ψ m
  have hr : 0 ≤ R := add_nonneg (sizeRate_nn _) (sizeRate_nn _)
  have ha : 2 ≤ A := by linarith only [r.length]
  have he := r.rate
  have hu : ‖h.combined π j‖ ≤ R*Real.exp (6*A) :=
    h.combined_bound j π hp (mul_nonneg hr (Real.exp_pos _).le) (r.channels h hl j hj)
  refine (mul_le_mul (motion_rate (F.pinned r₀) ha) hu (norm_nonneg (h.combined π j))
    (mul_nonneg (Real.exp_pos _).le (responseRate_nn m))).trans ?_
  calc
    _ = responseRate m * R * Real.exp (historyExponent m*A + 6*A) := by
      rw [Real.exp_add];ring
    _ ≤ Real.exp A * (β/2)^2 * Real.exp (historyExponent m*A + 6*A) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp he) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm _ ((β/2)^2),mul_assoc,← Real.exp_add,Shot.speed]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [ha])) hb.le

end TapeReady

end ShapeGauges
end Critical.Shield.Method.Vary
end
