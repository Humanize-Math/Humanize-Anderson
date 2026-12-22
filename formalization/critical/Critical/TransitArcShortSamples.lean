import Critical.TransitArcShortBudget
import Critical.TransitArcShortMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShortSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem desk_short (v : s.ReplayWindow J d) (k : ShortBudget q B J Z N)
    (hn : n < s.grid.k) (he : ((n+1:ℕ):ℝ) ≤ shortLength m*N)
    (hx : ‖kinetic x‖ ≤ β/1024) (hx' : ‖kinetic x'‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hL : ‖L‖ ≤ 1) (p : h.ReplayStep h' n v.X u)
    (hj : 0 ≤ J) (hm : |x'.1-x.1| ≤ J/(Real.exp (-N))^2*u)
    (hc : |x'.2.1-x.2.1| ≤ J*u)
    (hk : ∀ i j, |u⁻¹| * |G x' i j-G x i j| ≤ 2)
    (i : Fin (s.grid.tiles n).n) (z : Tape₀ n) :
    |h.deskSlope h' n a L u i z| ≤ 64*shortFund β N^8 ∧
    |h.deskIncrement h' n a L u i z| ≤ 12*(shortFund β N^8)^3 := by
  have hπ := v.scale.pi _ (s.grid.last _ hn)
  have h₀ := h.desk_pair h' hn (Or.inl rfl) hx hx' ha hL v.step v.gap v.potential hπ p hk
  have h₁ := h.desk_pair h' hn (Or.inr rfl) hx hx' ha hL v.step v.gap v.potential hπ p hk
  have hu := short_count he
  have hd := h.desk_motion h' hn (Nat.le_succ n) p.pos hj k.base k.potential hu hm hc hk
  have hd' := h.desk_motion h' hn le_rfl p.pos hj k.base k.potential hu hm hc hk
  have ht := Real.sq_sqrt (s.grid.pos (n+1)).le
  have hs := Meter.short_cell h₀ h₁ v.bound (v.short_radius hn) hd hd' k.price
    (h.desk_support (n:=n) i z) (h'.desk_support (n:=n) i z) ht
  exact hs.bound h₀.width h₀.unit (h₀.small.trans (by norm_num)) (by positivity) ht

end Room
end Gauge
end Critical.Shield.Method.Vary
