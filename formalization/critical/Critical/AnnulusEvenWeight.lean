import Critical.AnnulusEvenBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenWeightInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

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


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "n₀" => (⌊A⌋₊:ℝ)





open Tangent
open Outer.Residual
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open RollingNoise.Six


theorem weight_128 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 →
      Even.Bound ν₀ 128 h.firstWeight (Real.exp (9*A)) := by
  let c := 1+‖multiplication‖*(‖(1:Field)‖+‖retain‖)
  filter_upwards [signal_128 W φ m B,Gauge.account W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop c)] with A ha hc he
  intro s w h hw hL
  have hh := ha h hw hL
  have hm := hh.scale ‖retain‖
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
  have hb := ((Even.Bound.constant (le_of_eq
    (Real.norm_of_nonneg (norm_nonneg (1:Field))))).add hm (by decide)).scale ‖multiplication‖
  rw [Real.norm_of_nonneg (norm_nonneg multiplication)] at hb
  have hs : s.reserve ≤ Real.exp (8*A) := by
    refine (hc s).reserve.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  refine ((Even.Bound.constant ((Real.norm_of_nonneg s.reserve_pos.le).le.trans hs)).add
    hb (by decide)).mono ?_
  have h₁ : 1 ≤ Real.exp (8*A) := Real.one_le_exp_iff.mpr (by linarith only [s.pos])
  have h₂ : Real.exp (7*A) ≤ Real.exp (8*A) := Real.exp_le_exp.mpr (by linarith only [s.pos])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right he (Real.exp_pos (8*A)).le).trans_eq
    (show Real.exp A * Real.exp (8*A) = Real.exp (9*A) by rw [←Real.exp_add]; ring_nf))
  unfold c
  rw [add_mul,one_mul,mul_assoc,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_right (norm_nonneg _) h₁)
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) (norm_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
