import Critical.TransitArcReplayBegin
import Critical.TransitArcShortCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShortInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)


variable {X E : ℝ}
local notation "w₀" => Real.sqrt (s.grid.t (n+1))
local notation "g₀" => gateRate m switch_exists.choose

variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

theorem desk_start_small (hu : 0 < u) (hj : 0 ≤ J)
    (hb : B*Real.sqrt N*J+J ≤ A)
    (hm : |x'.1-x.1| ≤ J/(Real.exp (-N))^2*u)
    (hl : |x'.2.1-x.2.1| ≤ J*u) (z : Tape₀ n) :
    ‖(h'.play n 0).V z-(h.play n 0).V z‖ ≤ u*(A/s.startTime) := by
  have ht := micro_sq_le (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb (record s.pos 0).i
  rw [record_scale] at ht
  have hc := (s.start 0).hb
  have hn := s.pos
  have hA := (show 0 ≤ B*Real.sqrt N*J+J by positivity).trans hb
  refine (h.desk_first h' z).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hl (by positivity)) hm).trans ?_)
  refine le_trans (b := u*((B*Real.sqrt N*J+J)/(Real.exp (-N))^2)) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hb (by positivity)).trans
      (div_le_div_of_nonneg_left hA s.startTime_pos ht)) hu.le)
  rw [one_div,div_inv_eq_mul]
  ring

theorem short_time (s : Gauge W φ m B N) {k : ℕ} (hk : k ≤ s.grid.k) :
    s.grid.t k ≤ 2^k*s.startTime := by
  induction k with
  | zero => rw [pow_zero,one_mul,s.grid.start]
  | succ k ih =>
    have hh : 1+q.setup.g ≤ 2 := by linarith only [q.setup.small,q.setup.step]
    rw [pow_succ',mul_assoc]
    exact (s.grid.step k hk).2.trans (mul_le_mul hh (ih (Nat.le_of_succ_le hk))
      (s.grid.pos k).le (by norm_num))

theorem short_scale (s : Gauge W φ m B N) (hn : n < s.grid.k) (hl : l ≤ n+1)
    (ha : 0 ≤ A) (he : (2*(1+amplification m))^(n+1) ≤ A) :
    (1+amplification m)^l * (A/s.startTime) ≤ A^2/s.grid.t (n+1) := by
  have ht := s.startTime_pos
  have h₀ := amplification_nonneg m
  rw [le_div_iff₀ (s.grid.pos _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right h₀) hl) (by positivity))
    (short_time s hn) (s.grid.pos _).le (by positivity)).trans ?_
  refine le_trans (b := (2*(1+amplification m))^(n+1)*A) (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_right he ha).trans_eq (sq A).symm)
  rw [mul_pow]
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
