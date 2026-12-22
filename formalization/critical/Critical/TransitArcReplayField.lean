import Critical.TransitArcReplayCost
import Critical.TransitArcReplayResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} 
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)


variable {X E : ℝ}
local notation "w₀" => Real.sqrt (s.grid.t (n+1))
local notation "g₀" => gateRate m switch_exists.choose

structure ReplayStep (h : s.Room (-N,x,0)) (h' : s.Room (-N,x',0)) (n : ℕ)
    (X u : ℝ) : Prop where
  large : 256 ≤ X
  gate : g₀ ≤ X
  pos : 0 < u
  short : u ≤ 1/X^3
  begin_dist : Real.exp (historyExponent m*N)*(dist (par x') (par x)*s.reserve) ≤ X*u
  begin_V : ∀ z, Real.exp (historyExponent m*N)*‖(h'.play n 0).V z-(h.play n 0).V z‖ ≤ X*u

namespace ReplayStep
variable {h h'} (p : h.ReplayStep h' n X u)
include p

theorem positive : 0 < X := lt_of_lt_of_le (by norm_num : (0:ℝ) < 256) p.large

theorem history (hn : n < s.grid.k) (hl : l ≤ n+1) (z : Tape₀ n) :
    ‖(h'.play n l).V z - (h.play n l).V z‖ ≤ X*u := by
  let A := Real.exp (historyExponent m*N)
  have he : 0 < A := Real.exp_pos _
  have hx : dist (par x') (par x)*s.reserve ≤ X*u/A := by
    rw [le_div_iff₀ he,mul_comm]
    exact p.begin_dist
  have hv : ‖(h'.play n 0).V z - (h.play n 0).V z‖ ≤ X*u/A := by
    rw [le_div_iff₀ he,mul_comm]
    exact p.begin_V z
  exact (h'.desk_exp h hn z hl hx hv).trans_eq (mul_div_cancel₀ _ he.ne')

theorem shifted_cost (hn : n < s.grid.k) (hl : l ≤ n+1) (z : Tape₀ n)
    (he : 0 < E) (he' : E ≤ 1/X^3) :
    Decay.Prepared (((E*u⁻¹:ℝ):ℂ) • ((h'.play n l).V z - (h.play n l).V z)) w₀ heatCost := by
  have hx := p.positive
  have hu := p.pos
  have hg := switch_exists.choose_spec
  have h₀ : dist (par x') (par x)*s.reserve ≤ X*u := by
    refine le_trans ?_ p.begin_dist
    exact le_mul_of_one_le_left (mul_nonneg dist_nonneg s.reserve_pos.le)
      (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) s.pos.le))
  refine fun {_ _} g hh => h.desk_chord_cost h' hn hl z ?_ g hh
  intro k hk y
  have hm := h'.desk_mask h hn hk z hg.1.le hg.2 h₀ (p.history hn (Nat.le_succ_of_le hk) z) y
  have hb : g₀ * s.grid.t (k+1) ≤ X :=
    (mul_le_of_le_one_right (gateRate_nonneg m hg.1.le)
      (s.grid.unit _ (hk.trans_lt hn))).trans p.gate
  rw [abs_mul,abs_inv,abs_of_pos he,abs_of_pos hu]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he' (by positivity))
    (hm.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (abs_nonneg _) (by positivity)).trans ?_
  rw [show 1/X^3*u⁻¹*(X*(X*u)) = 1/X by field_simp; ring]
  exact one_div_le_one_div_of_le zero_lt_one (show 1 ≤ X by linarith only [p.large]) |>.trans
    (by norm_num)

end ReplayStep
end Room
end Gauge
end Critical.Shield.Method.Vary
