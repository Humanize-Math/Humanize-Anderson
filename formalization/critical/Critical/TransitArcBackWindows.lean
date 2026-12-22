import Critical.TransitArcBackSegment
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackWindowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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
local notation "τ" => RealAxis.HeatSymbol.time


variable {d u₀ u₁ : ℝ}

def TerminalWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R T κ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ (g : Gauge W φ m B (scale j)),
    C ≤ Real.exp (β/2*scale j) ∧ g.ShortTerminal D₀ R T κ C

theorem BoardTests.terminal_windows [StandardBorelSpace Ω] [Nonempty Ω]
    (h : BoardTests W φ m B A κ) (hb : β ≤ 1/100000000)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N)
    (he : ∀ᶠ J in atTop, ∀ᶠ N in atTop, EdgeRange W φ m.half B J A N)
    (hR : 0 < R) (hv : 2*R ≤ A) (ht : 0 < T) :
    TerminalWindows W φ m.half B R T κ := by
  intro D hD
  obtain ⟨C,hC,h⟩ := (h.survey hb he).short_terminal hb hclip hcore hR hv ht D hD
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine ⟨C,hC,?_⟩
  have hp := half_pos (half_pos q.beta)
  filter_upwards [eventually_ge_atTop (n+1),
    scale_tendsto.eventually (eventually_ge_atTop (C/(β/2/2)))] with j hj he₁ g₀
  refine ⟨le_trans ((div_le_iff₀ hp).mp he₁) ?_,?_⟩
  · rw [mul_comm]
    linarith only [Real.add_one_le_exp (β/2/2*scale j)]
  cases j with
  | zero => omega
  | succ j => exact hn j (by omega) g₀

end Gauge
end Critical.Shield.Method.Vary
