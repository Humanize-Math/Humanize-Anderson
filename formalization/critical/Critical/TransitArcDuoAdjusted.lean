import Critical.TransitArcDuoZero
import Critical.TransitArcDuoPrice
import Critical.TangentFlowSpaceAdapted
import Critical.TangentFlowPulseDark
import Critical.TransitArcMeanRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDuoAdjustedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}

include hw in
theorem adjusted_zero (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (ht : p₀.Transports (h.contact hj hy).G)
    (hn : Wide N) (hs : 0 ≤ σ) (hr : Cubic.Warm.Interval N θ f d₀ (radiusTime y) K)
    (hc : Openings W (h.adjustedForm U c₀ hj hy (forward s₀ x.2.1 X))
      N θ f d₀ (radiusTime y) (1/Real.sqrt N) (duoScale N σ) (Cubic.Warm.reach N)) :
    ZeroTest law₀ y (h.records s₀ X j y) (tangentSize (Tangent.Origin.root N) σ) := by
  have hp := zero_lt_one.trans_le hn.1
  have hg : 0 ≤ 1/Real.sqrt N := by positivity
  have hh : 0 ≤ duoScale N σ := mul_nonneg (by positivity) hs
  have he := (h.form_calibrated U c₀ hw hj hy _).prices ht (hr.valid hc hg hh) hg hh
  exact zero_test (h.form_line hw hj hy _) (h.form_bands hj hy s₀ X)
    (he.2.1.trans (mul_le_mul_of_nonneg_left (hn.duo hs) (Alarm.Mass.pos _).le))

end Room
end Gauge
end Critical.Shield.Method.Vary
