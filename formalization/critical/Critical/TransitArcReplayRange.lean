import Critical.TransitArcReplaySpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayRangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

structure ReplayWindow (s : Gauge W φ m B M) (J : ℝ) (d : GridDrop.Rates β C Z θ₁) where
  X : ℝ
  A : ℝ
  θ : ℝ
  κ : ℝ
  geometric : CrossRange m φ B θ d
  scale : CrossWindow q B M C θ
  bound : Meter.ReplayRate (β/2) heatCost A κ
  small : θ₁ ≤ κ/2
  price : A ≤ X
  estimate : X^79 ≤ Real.exp (C*M)
  large : 256 ≤ X
  gate : gateRate m switch_exists.choose ≤ X
  step : 1/X^3 ≤ β/2048
  gap : 1/(β/2/2) ≤ X
  total : J < Real.exp (2*M)
  account : s.Account (Real.exp (2*M))
  formula : X = Real.exp (historyExponent m*M)*(Real.exp (2*M))^6

theorem replay_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ C Z θ₁, ∃ d : GridDrop.Rates β C Z θ₁, ∀ᶠ M in atTop,
      ∀ s : Gauge W φ m B M, Nonempty (s.ReplayWindow J d) := by
  obtain ⟨A,κ,hb⟩ := Meter.replay_rates (half_pos q.beta) (by unfold heatCost; positivity :
    0 ≤ heatCost)
  let c := historyExponent m+12
  have hc : 0 < c := add_pos_of_nonneg_of_pos (historyExponent_nonneg m) (by norm_num)
  obtain ⟨C,Z,θ₁,θ,d,hC,_,hs,hg⟩ := cross_range m φ B (79*c) 0 (κ/2) (half_pos hb.decay)
  refine ⟨C,Z,θ₁,d,?_⟩
  have he := Real.tendsto_exp_atTop.comp
    ((tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop).const_mul_atTop hc)
  have he' := Real.tendsto_exp_atTop.comp
    ((tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  filter_upwards [hg.windows,account W φ m B,he.eventually (eventually_ge_atTop A),
    he.eventually (eventually_ge_atTop 256),he.eventually
      (eventually_ge_atTop (gateRate m switch_exists.choose)),
    he.eventually (eventually_ge_atTop (1/(β/2/2))),he.eventually (eventually_ge_atTop (2048/β)),
    he'.eventually (eventually_gt_atTop J)] with M hw ha hp hl ht hd hβ hJ s
  let X := Real.exp (c*M)
  change 256 ≤ X at hl
  change 2048/β ≤ X at hβ
  have hu : 1 ≤ X := le_trans (by norm_num) hl
  have hX : 0 < X := Real.exp_pos _
  refine ⟨⟨X,A,θ,κ,hg,hw,hb,hs,hp,?_,hl,ht,?_,hd,hJ,ha s,?_⟩⟩
  · rw [show X = Real.exp (c*M) from rfl,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC s.pos.le
  · have hh : X ≤ X^3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hu (by decide : 1 ≤ (3:ℕ)))
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2048)]
    linarith only [(div_le_iff₀ q.beta).mp (hβ.trans hh)]
  unfold X c
  rw [← Real.exp_nat_mul,← Real.exp_add]
  norm_num
  ring_nf

namespace ReplayWindow
variable (h : g.ReplayWindow J d)
include h

theorem grow : (Real.exp (2*M))^6 ≤ h.X := by
  conv_rhs => rw [h.formula]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr
    (mul_nonneg (historyExponent_nonneg m) g.pos.le))

theorem potential : q.setup.potential/g.startTime ≤ h.X :=
  h.account.spread.trans ((pow_le_pow_right₀ h.account.one (by decide : 4 ≤ (6:ℕ))).trans h.grow)

theorem time {n : ℕ} (hn : n < g.grid.k) : 1/g.grid.t (n+1) ≤ h.X :=
  (one_div_le_one_div_of_le g.startTime_pos (g.grid.first _ hn)).trans
    (h.account.start.trans ((pow_le_pow_right₀ h.account.one (by decide : 3 ≤ (6:ℕ))).trans h.grow))

end ReplayWindow
end Gauge
end Critical.Shield.Method.Vary
