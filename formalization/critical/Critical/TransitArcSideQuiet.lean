import Critical.TransitArcSideTape
import Critical.TransitArcSideClear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideQuietInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem desk_quiet (n : ℕ) (i : Fin (s.grid.tiles n).n) (z : ℕ → Ω)
    (hd : 0 ≤ A) (hf : ∀ l ∈ Alarm.Mass.neighborhood (s.grid.tiles n) i (A+6), z ∉ s.labels x n l) :
    let m₀ := m.restoredTape W φ h.data.i s.grid n z
    Meter.LocalMatch ((h.play n n).V m₀) ((h.play n (n+1)).V m₀)
      ((s.grid.tiles n).center i) (A*Real.sqrt (s.grid.t (n+1))/2) := by
  dsimp only
  rw [h.desk_pre,h.desk_post]
  exact Meter.side_clear (Live:=fun l => z ∈ s.labels x n l)
    (Real.sqrt_pos.mpr (s.grid.pos _)) hd hf (h.site_clear n z)

theorem side_quiet (v : s.ReplayWindow J d) (hn : n < s.grid.k)
    (b : Meter.ReplayPair (h.play n n) (h'.play n n) h.data.G h'.data.G a L
      w₀ (s.grid.t (n+1)) (β/2) heatCost v.X u)
    (g : Meter.ReplayPair (h.play n (n+1)) (h'.play n (n+1)) h.data.G h'.data.G a L
      w₀ (s.grid.t (n+1)) (β/2) heatCost v.X u)
    (i : Fin (s.grid.tiles n).n) (z : ℕ → Ω)
    (hf : ∀ l ∈ Alarm.Mass.neighborhood (s.grid.tiles n) i (Z*N+6),
      z ∉ s.labels x n l ∪ s.labels x' n l) :
    let m₀ := m.restoredTape W φ h.data.i s.grid n z
    |h.sideSlope h' n (n+1) a L u i m₀ - h.sideSlope h' n n a L u i m₀| ≤
      Real.exp (-(β/2)*N) := by
  have hz := mul_pos d.sep s.pos
  have h₀ := h.desk_quiet n i z hz.le (fun l hl h => hf l hl (Or.inl h))
  have h₁ := h'.desk_quiet n i z hz.le (fun l hl h => hf l hl (Or.inr h))
  dsimp only at h₁
  rw [h'.desk_same h] at h₁
  have he := (Meter.side_read b g v.bound v.price (mul_pos hz b.width).le h₀ h₁
    (Real.sq_sqrt (s.grid.pos _).le) (v.time hn)).2
  rw [Meter.replayTail,mul_div_cancel_right₀ _ b.width.ne'] at he
  intro m₀
  rw [abs_sub_comm]
  refine he.trans ((mul_le_mul_of_nonneg_right
    ((half_le_self (pow_nonneg b.pos.le 79)).trans v.estimate) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right d.spare s.pos.le,
    mul_le_mul_of_nonneg_right v.small hz.le,mul_pos d.decay hz]

end Room
end Gauge
end Critical.Shield.Method.Vary
