import Critical.TransitArcLoopReads
import Critical.TransitArcLoopLines
import Critical.TransitArcLoopProduct
import Critical.TransitArcLoopForce

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLoopTwoInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (packet limitAt cubicGap plainForce)

def TwoTerms (μ : Measure (ℕ → Ω)) (a : RealAxis.HeatSymbol) (t : ℝ)
    (V : Cubic.Channels (ℕ → Ω)) (d : ℂ) (k l : Grid 4) (D : ℝ) :=
  ‖cubicGap μ a t V d k l + cubicGap μ a t V d (-k) l‖ ≤ D/16 ∧
  ‖plainForce μ a t V k l‖ ≤ D/16

include hw in
theorem loop_pieces (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (e : Evidence law₀ (h.records s₀ X j y) (radiusTime y) N σ)
    (ht : radiusTime y ≤ 1/N) (hn : Wide N) (hs : 0 ≤ σ)
    (hd : Cubic.Feed.Diagonal law₀ y (h.records s₀ X j y)
      (meanSize (H₀)) (tangentSize (H₀) σ)) {k : Grid 4} (hk : Low k) (l : Grid 4)
    (hc : TwoTerms law₀ a₀ y (h.records s₀ X j y)
      (metricSymbol (h.kineticTrace s₀ X j y) k) k l (limitAt N (packet N σ) r y l)) :
    Cubic.Feed.Pieces law₀ a₀ y (h.records s₀ X j y) (metricSymbol (h.kineticTrace s₀ X j y) k)
      (metricSymbol (h.kineticForce s₀ X j y) k) k l (limitAt N (packet N σ) r y l) := by
  have hp := zero_lt_one.trans_le hn.1
  have h₀ : radiusTime y ≤ 1/(H₀)^100 := by rw [hundred hp]; exact ht
  have h₁ : 16 ≤ H₀ := by linarith only [hn.2.1]
  have h₂ : 16 ≤ (H₀)^100 :=
    h₁.trans (le_self_pow₀ (by linarith only [h₁]) (by decide))
  have hu := h₀.trans (one_div_le_one_div_of_le (by norm_num) h₂)
  have he := e.trace hu hn hs hk
  have hf := h.loop_force_symbol hw hm s₀ X hj hy e hu hn hs hk
  obtain ⟨U,hh,hv,hc₀,_⟩ := e
  obtain ⟨h₃,h₄,h₅⟩ := hc₀.small_lines hh hv hn hs a₀ k l
  exact ⟨h₃,hc.1,hc.2,Cubic.Feed.base_price hn hs h₀
    (hd.price (hu.trans (by norm_num)) hk a₀).2 he h₄ h₅,
    Cubic.Feed.matrix_price hn hs h₀ hk he hf h₄ hd.scalar⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
