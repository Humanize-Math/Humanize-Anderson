import Critical.TransitArcSideIntegrate
import Critical.TransitArcSideTiles

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {hn : n < g.grid.k}
variable {Q Q' : (ℕ → Ω) → UnitTorusOperator}

theorem side_shifted
    (hk : ∀ᶠ u in 𝓝[>] (0:ℝ), Nonempty (g.SideTile n hn d Y F r a L σ u))
    (ha : ShiftPrice β C Z θ₁ M) (hb : SidePrice β M Z)
    (hc : (g.dropBudget d n hn).cost ≤ (GridDrop.jump β M)^2)
    (ha₀ : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (h₁ : ∀ᶠ u in 𝓝 r, Meter.Secure (Y u) (g.grid.t n) a A ∧
      Meter.Secure (Y u) (g.grid.t (n+1)) a E ∧ Meter.Secure (F u) (g.grid.t (n+1)) a E)
    (h₂ : ∀ᶠ u in 𝓝[>] (0:ℝ),
      Meter.Secure (Y (shiftBy r σ u)) (g.grid.t (n+1)) (a+u • L) E ∧
      Meter.Secure (F (shiftBy r σ u)) (g.grid.t (n+1)) (a+u • L) E)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (Y u) (g.grid.t n) a z) (Q z) r)
    (hq : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (F u) (g.grid.t (n+1)) a z) (Q' z) r)
    (h₃ : SideMoment (g.grid.tiles n) law₀ (Y r) (g.grid.t (n+1)) a L
      (Meter.changeScreen (Y r) (g.grid.t n) (g.grid.t (n+1)) a Q) σ (shiftMoment β M))
    (h₄ : SideMoment (g.grid.tiles n) law₀ (F r) (g.grid.t (n+1)) a L Q' σ (shiftMoment β M)) :
    Shifted (g.dropBudget d n hn) (g.grid.tiles n) law₀ Y F r (g.grid.t (n+1)) a L σ
      (GridDrop.envelope β M) := by
  have ht := g.grid.pos (n+1)
  have he := h₁.mono fun _ h => h.2.1
  have h₀ := h₃.shifts ht ha₀ hl he (h₂.mono fun _ h => h.1)
    (hp.mono fun z hz => Meter.Drop.transfer (h₁.mono fun _ h => h.1) he hz)
    (hk.mono fun _ h => h.some.start.single.law)
  have h₅ := h₄.shifts ht ha₀ hl (h₁.mono fun _ h => h.2.2)
    (h₂.mono fun _ h => h.2) hq (hk.mono fun _ h => h.some.stop.single.law)
  constructor
  · filter_upwards [hk,h₀,h₅] with u hu hy hf
    exact (hu.some.variances ha hb hc hy hf).1
  filter_upwards [hk,h₀,h₅] with u hu hy hf
  exact Or.inr (hu.some.variances ha hb hc hy hf).2

end Gauge
end Critical.Shield.Method.Vary
