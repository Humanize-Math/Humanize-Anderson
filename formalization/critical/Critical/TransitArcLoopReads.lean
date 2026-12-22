import Critical.TransitArcLoopProjection
import Critical.TransitArcLoopEvidence
import Critical.TransitArcLoopLimits
import Critical.TransitArcLoopMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLoopReadsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)



open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

theorem Evidence.trace {V : Cubic.Channels (ℕ → Ω)} (e : Evidence law₀ V (radiusTime y) N σ)
    (hu : radiusTime y ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ) {l : Grid 4} (hl : Low l) :
    ‖(metricSymbol (Tangent.Match.project (Cubic.paired law₀ V)) l : ℂ)‖ ≤ (H₀)^14*σ := by
  obtain ⟨U,hu₁,hv,_,_,_,ha⟩ := e
  have hp := Alarm.Mass.pos y
  have ht := ((density_mean hu₁ ha).stencil hp).variation
  change Cubic.Variation (Cubic.paired law₀ (bands U)) _ _ _ at ht
  rw [hv,smooth_slots] at ht
  exact (hl.symbol _).trans ((mul_le_mul_of_nonneg_left
    (Cubic.Feed.project_unsmooth hp.le hu ht) (by norm_num)).trans (hn.low_price hs))

include hw in
theorem loop_force_symbol (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (e : Evidence law₀ (h.records s₀ X j y) (radiusTime y) N σ)
    (hu : radiusTime y ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ) {l : Grid 4} (hl : Low l) :
    ‖(metricSymbol (h.kineticForce s₀ X j y) l : ℂ)‖ ≤ σ/(H₀)^25 := by
  obtain ⟨U,h₁,hv,_,hc,hd,_⟩ := e
  have hp := Alarm.Mass.pos y
  have ha := h.active hj hy
  have hh := residual_stencil h₁ (matrixCube_of_upper h.data.symm h.data.cube) hv hd
  have he := h.records_balanced hm s₀ X hj hy
  have hf := ha.sources (h.safe_meas hj) (h.finite_jet hw hj (forward s₀ x.2.1 X)) he
  have ht := duo_force h₁ hv hc hh hf (fun k => Cubic.warm_small hp.le k)
  exact (hl.symbol _).trans ((mul_le_mul_of_nonneg_left
    (Cubic.Feed.project_unsmooth hp.le hu ht) (by norm_num)).trans (hn.high_price hs))

end Room
end Gauge
end Critical.Shield.Method.Vary
