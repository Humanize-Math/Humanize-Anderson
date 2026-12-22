import Critical.TangentSweepBill
import Critical.SpatialTotalPackets

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepFeesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Tangent.Even Slice
open scoped ENNReal
namespace Room
variable (h : s.Room w) {i : ℕ} (hi : i < s.grid.k) (v : Input)
    (V : ℕ → (ℕ → Ω) → UnitTorusOperator)
local notation "c₀" => h.faceContact hi
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "μ" => (Measure.restrict ν₀ (h.safe j))
local notation "t₀" => s.grid.t (i+1)
local notation "X₀" => Real.exp (2*A)
local notation "n₀" => (⌊A⌋₊:ℝ)


def sweepDepth (m : Method q.setup) : Spatial.Deep.Depth :=
  ⟨max 1 (256*(historyExponent m+256)), le_max_left _ _⟩

theorem sweep_event_price (m : Method q.setup) (ha : 1 ≤ A) :
    2*Real.exp (-(6*(sweepDepth m).val)*A) ≤
      Real.exp (-256*((historyExponent m+256)*A)) := by
  have hh := (sweepDepth m).property
  have he : 256*(historyExponent m+256) ≤ (sweepDepth m).val := le_max_right _ _
  have hx : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hh (zero_le_one.trans ha),
    mul_le_mul_of_nonneg_right he (zero_le_one.trans ha),ha]

theorem sweep_raw_price (m : Method q.setup) (ha : 0 ≤ A) :
    sweepRaw m A ≤ 3*Real.exp ((historyExponent m+123)*A) := by
  have hh := historyExponent_nonneg m
  have hr : 1 ≤ Slice.raw m A := Real.one_le_exp_iff.mpr (by positivity)
  have he : 1+2*Slice.raw m A ≤ 3*Slice.raw m A := by linarith only [hr]
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ ((Real.exp (2*A))^3)^14)).trans_eq ?_
  rw [Slice.raw,mul_left_comm,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  push_cast
  ring_nf

theorem sweep_budget_price (m : Method q.setup) (ha : 0 ≤ A)
    (hl : leak (⌊A⌋₊:ℝ) * Real.exp ((historyExponent m+123)*A) ≤ Real.exp (-A/5)) :
    sweepBudget m A ≤ (12+(1+6/β)^2)*Real.exp (-A/6) := by
  have hh := historyExponent_nonneg m
  have hβ := q.beta
  have hp := Real.exp_pos (-A/6)
  have hv : Real.exp (8*A) ≤ Slice.raw m A :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hh]) ha)
  have he : Real.exp (8*A)+2*Slice.raw m A ≤ 3*Slice.raw m A := by linarith only [hv]
  have h₁ : (Real.exp (2*A))^3 * (Real.exp (-(heatReserve m)*A)*
      (Real.exp (8*A)+2*Slice.raw m A)) ≤ 3*Real.exp (-A/6) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      (by positivity : 0 ≤ (Real.exp (2*A))^3)).trans ?_
    rw [Slice.raw,mul_left_comm (Real.exp (-(heatReserve m)*A)) 3,
      mul_left_comm _ 3,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    unfold heatReserve
    push_cast
    linarith only [ha,mul_nonneg hβ.le ha,mul_nonneg (abs_nonneg (crudePrice m)) ha]
  have h₂ : (1+6/β)^2*(Real.exp (-A/6)/4) ≤ (1+6/β)^2*Real.exp (-A/6) :=
    mul_le_mul_of_nonneg_left (div_le_self hp.le (by norm_num)) (sq_nonneg _)
  have h₃ : 3*leak (⌊A⌋₊:ℝ)*sweepRaw m A ≤ 9*Real.exp (-A/6) := by
    refine (mul_le_mul_of_nonneg_left (sweep_raw_price m ha)
      (by unfold leak; positivity : 0 ≤ 3*leak (⌊A⌋₊:ℝ))).trans ?_
    have h₄ : Real.exp (-A/5) ≤ Real.exp (-A/6) := Real.exp_le_exp.mpr (by linarith only [ha])
    linarith only [hl,h₄]
  unfold sweepBudget
  linarith only [h₁,h₂,h₃]

theorem sweep_refund (m : Method q.setup) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ v : Input, A^d*sweepBudget m A +
      sweepRaw m A*Real.exp (-((historyExponent m+256)*A)) ≤ thermalBudget β A v := by
  filter_upwards [eventually_ge_atTop (1:ℝ),late_discount (historyExponent m+123),
    polynomial_margin (15+(1+6/β)^2) d (by norm_num : (1:ℝ)/9 < 1/6)]
    with A ha hl hp v
  have ha₀ := zero_le_one.trans ha
  have he : sweepRaw m A*Real.exp (-((historyExponent m+256)*A)) ≤ 3*Real.exp (-A/6) := by
    refine (mul_le_mul_of_nonneg_right (sweep_raw_price m ha₀) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha₀])) (by norm_num)
  have hβ := q.beta
  have hu : Real.exp (-A/9) ≤ thermalBudget β A v :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_mul_of_one_le_left
      (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
  rw [show -(1/6:ℝ)*A= -A/6 by ring, show -(1/9:ℝ)*A= -A/9 by ring] at hp
  refine (add_le_add (mul_le_mul_of_nonneg_left (sweep_budget_price m ha₀ hl.1)
    (pow_nonneg ha₀ d)) he).trans (le_trans ?_ (hp.trans hu))
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=d) ha) (Real.exp_pos (-A/6)).le]

end Room
end Gauge
end Critical.Shield.Method.Vary
