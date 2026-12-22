import Critical.TransitArcShortPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShortRangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ReplayWindow.short_radius (h : g.ReplayWindow J d) {n : ℕ} (hn : n < g.grid.k) :
    Meter.ShortRadius (Real.sqrt (g.grid.t (n+1))) h.X h.A h.κ (Z*M) := by
  have hp : 1 ≤ h.X := le_trans (by norm_num) h.large
  have hx := zero_lt_one.trans_le hp
  have hz := mul_pos d.sep g.pos
  refine ⟨hz,h.price,?_⟩
  rw [Real.sq_sqrt (g.grid.pos _).le]
  refine le_trans (b := 1/h.X) ?_ ((one_div_le_one_div_of_le
    (by have ht := g.grid.pos (n+1); positivity) (h.time hn)).trans_eq (one_div_one_div _))
  rw [le_div_iff₀ hx,mul_right_comm,← pow_succ]
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hp (by decide : 9 ≤ (79:ℕ))).trans
    h.estimate) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right d.spare g.pos.le,
    mul_pos d.positive g.pos,mul_le_mul_of_nonneg_right h.small hz.le,mul_pos d.decay hz]

def shortLength (m : Method q.setup) := β/2000/(1+amplification m)

theorem shortLength_pos (m : Method q.setup) : 0 < shortLength m :=
  div_pos (div_pos q.beta (by norm_num)) (add_pos_of_pos_of_nonneg zero_lt_one (amplification_nonneg m))

theorem short_count {n : ℕ} (hn : ((n+1:ℕ):ℝ) ≤ shortLength m*M) :
    (2*(1+amplification m))^(n+1) ≤ shortFund β M := by
  have ha := amplification_nonneg m
  have h₁ : 2*(1+amplification m) ≤ Real.exp (1+amplification m) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp 1])
      (by linarith only [Real.add_one_le_exp (amplification m)]) (by positivity)
      (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (by positivity) h₁ _).trans ?_
  rw [← Real.exp_nat_mul,shortFund,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [shortLength,mul_right_comm,div_mul_cancel₀ _ (by positivity)]

end Gauge
end Critical.Shield.Method.Vary
