import Critical.TransitArcSidePrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}

structure SideWindow (q : Plan β) (B J M : ℝ) (d : GridDrop.Rates β C Z θ₁) : Prop where
  start : ShortBudget q B J Z M
  price : SidePrice β M Z
  alarm : AlarmWindow β B M
  cost : ∀ (hn : 0 < M) {ρ : ℝ} (hr : 0 < ρ) (ht : ρ ≤ 1),
    (d.atScale hn hr ht).cost ≤ (GridDrop.jump β M)^2

theorem side_windows (q : Plan β) (B : ℝ) (hj : 0 ≤ J) (d : GridDrop.Rates β C Z θ₁) :
    ∀ᶠ M in atTop, SideWindow q B J M d := by
  filter_upwards [short_budgets q B hj d.sep,side_prices q.beta d.sep,alarm_windows q.beta B,
      d.cost] with M h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

end Gauge
end Critical.Shield.Method.Vary
