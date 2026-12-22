import Critical.TransitArcRawBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem desk_raw (v : s.ReplayWindow J d) (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (hx : ‖kinetic x‖ ≤ β/1024) (hx' : ‖kinetic x'‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (p : h.ReplayStep h' n v.X u)
    (hk : ∀ i j, |u⁻¹| * |G x' i j-G x i j| ≤ 2) (z : ℕ → Ω) :
    ‖u⁻¹ • (Meter.reaction (s.gridPhase l x') (s.grid.t (n+1)) a z -
      Meter.reaction (s.gridPhase l x) (s.grid.t (n+1)) a z)‖ ≤ w₀^6*v.X^8 := by
  have hh := h.desk_pair h' hn hl hx hx' ha (show ‖(0:Coordinates.Kinetic)‖ ≤ 1 by simp)
    v.step v.gap v.potential (v.scale.pi _ (s.grid.last _ hn)) p hk
  have h₀ : 1024 ≤ v.X := by
    refine le_trans ?_ v.grow
    have he : 4 ≤ Real.exp (2*N) := by
      rw [two_mul,Real.exp_add]
      have hN : 2 ≤ Real.exp N := by linarith only [s.large,Real.add_one_le_exp N]
      exact (le_of_eq (by norm_num : (4:ℝ) = 2*2)).trans
        (mul_le_mul hN hN (by norm_num) (Real.exp_pos _).le)
    exact le_trans (by norm_num : (1024:ℝ) ≤ 4^6) (pow_le_pow_left₀ (by norm_num) he 6)
  rw [h'.desk_reaction hl,h.desk_reaction hl,h'.desk_same h]
  exact hh.raw_bound h₀ (Real.sq_sqrt (s.grid.pos _).le) (v.time hn) _

end Room
end Gauge
end Critical.Shield.Method.Vary
