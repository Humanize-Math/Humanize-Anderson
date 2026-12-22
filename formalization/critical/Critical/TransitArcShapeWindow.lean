import Critical.TransitArcShapeTable
import Critical.TransitArcShapeBands

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShapeWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => RealAxis.HeatSymbol.time


structure ShapeWindow (β N M ξ : ℝ) : Prop where
  allowance : ShapeAllowance β (N^ξ)
  frequency : 2*Real.pi ≤ β*M

theorem shape_windows (hb : 0 < β) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, ∀ N : ℝ, scale j ≤ 2*N → ShapeWindow β N (scale j) ξ := by
  obtain ⟨A,_,ha⟩ := shape_allowance hb
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hξ).eventually
    (eventually_ge_atTop A))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n)),
    (scale_tendsto.const_mul_atTop hb).eventually (eventually_ge_atTop (2*Real.pi))]
    with j hj hπ N hm
  refine ⟨?_,hπ⟩
  intro Ω _ μ _ G hG d t a hD hv hs ht hp u hu i k
  exact (ha hG hD hv hs ht hp _ hu i k).trans (mul_le_mul_of_nonneg_left
    (hn N (by linarith only [hj,hm])) (norm_nonneg _))

end Gauge
end Critical.Shield.Method.Vary
