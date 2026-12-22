import Critical.TransitArcTurnSparse
import Critical.TransitArcTurnSum
import Critical.TransitArcTurnWindows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

local notation "τ₀" => g.grid.logPoint (j+1)

include hw in
theorem switch_info (hi : MeanPath.Interior (g.sample x) P R u)
    (hx : Trajectory.Body.Safe β J M x) (fr : g.FreeLevel x) (p : Fit N M θ)
    (hs : 0 < σ) (hn : Wide N) (hb : 0 < f)
    (ha : TurnPrices W φ m B J R f d₀ N)
    (he : EvidenceLift W φ m B J R f d₀ N)
    (hl : SparseTurnLaw W φ m B f C M)
    (q₀ : g.Shot y) (hy : y ≤ endTime) (s₀ : ℝ) (X : Bloc)
    (hj : j < g.grid.firstFace y) (hk : j+1 < g.grid.k)
    (hm : h.MatchedSwitch (Nat.lt_of_succ_lt hk) (forward s₀ x.2.1 X) σ f C)
    (ht : -M ≤ τ₀) (h₁ : τ₀ < endTime) (h₂ : radiusTime (τ₀) ≤ 1/16)
    (hu : h.DuoProbe (Nat.lt_of_succ_lt hk).le (g.grid.arc_right j) (forward s₀ x.2.1 X) N σ f d₀)
    (hv : h.DuoProbe hk.le (g.grid.arc_left (j+1)) (forward s₀ x.2.1 X) N σ f d₀) :
    EdgeInfo law₀ (h.records s₀ X j (τ₀)) (h.records s₀ X (j+1) (τ₀))
      (h.kineticTrace s₀ X j (τ₀)) (τ₀) N σ := by
  obtain ⟨hlift,⟨D,c,hD⟩,⟨K,hK⟩,_⟩ := ha
  have hk' := Nat.lt_of_succ_lt hk
  let v := forward s₀ x.2.1 X
  have h₃ := mul_nonneg hb.le g.pos.le
  have hp := g.grid.arc_right j
  have hq := g.grid.arc_left (j+1)
  have hc := hl h v hi hx fr q₀ hy hn.1 p.low hs.le hj hk hm
    (h.level_price hD p hi hx hk' hp ht h₁ h₃)
    (h.level_price hD p hi hx hk hq ht h₁ h₃)
  have hu₀ := hlift p hi hx h hw hs.le s₀ X hk' hp ht h₁ hu
  have hv₀ := hlift p hi hx h hw hs.le s₀ X hk hq ht h₁ hv
  have ht₀ := Alarm.Mass.pos (τ₀)
  have hd := hc.boundary hu₀ hv₀ hK ht₀ (h₂.trans (by norm_num)) hs.le
  have hp₀ := zero_lt_one.trans p.positive
  exact edge_info (Readout.reference h.data)
    (he p hi hx h hw hs.le s₀ X hk' hp ht h₁ hu)
    (he p hi hx h hw hs.le s₀ X hk hq ht h₁ hv) h₂ hn hs.le
    (hd.turns (h.form_line hw hk'.le hp v) (h.form_line hw hk.le hq v)
      (h.form_bands hk'.le hp s₀ X) (h.form_bands hk.le hq s₀ X)
      ht₀ h₂ (by positivity) hs.le)

end Room
end Gauge
end Critical.Shield.Method.Vary
