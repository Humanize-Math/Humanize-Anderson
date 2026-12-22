import Critical.TransitArcBackSignal
import Critical.TransitArcBackAge
import Critical.TransitArcBackDiscount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackEstimateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Wide ZeroTest tangentSize fees Each discounted)
local notation "endTime" => -β*M
local notation "H₀" => Tangent.Origin.root N

include hw in
theorem backwards_zero (hm : MovingProbes m) (p : Fit N M θ)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hn : Wide N) (he : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ H₀) (hσ : 0 ≤ σ)
    (q₁ : g.Shot (endTime)) (s₀ : ℝ) (X : Bloc)
    (hf : ∀ n ∈ Icc i (g.grid.firstFace (endTime)), ∀ t ∈ g.grid.arc n, t ∈ Icc r (endTime) →
      ZeroTest law₀ t (h.records s₀ X n t) (tangentSize (H₀) σ))
    (hs : fees g.grid.logPoint (h.massSignal s₀ X) i (g.grid.firstFace (endTime)) ≤ σ/N)
    (hb : radiusTime (endTime)*‖h.massSignal s₀ X (g.grid.firstFace (endTime)) (endTime)‖ ≤
      Real.exp (β/2*M)*σ)
    (hj : j ∈ Icc i (g.grid.firstFace (endTime))) (hy : y ∈ g.grid.arc j)
    (ht : y ∈ Icc r (endTime)) (hy' : y ≤ -(2*β)*M) :
    radiusTime y * ‖Cubic.Feed.B law₀ (h.records s₀ X j y) 0‖ ≤ tangentSize (H₀) σ := by
  have ha : 0 ≤ tangentSize (H₀) σ := by
    have hh : 0 < H₀ := by linarith only [hn.2.1]
    unfold tangentSize
    positivity
  rw [← h.massSignal_norm hw s₀ X (hj.2.trans q₁.bound) y]
  refine discounted (F:=h.massFeed s₀ X) g.grid.logPoint_mono q₁.arc ha ?_ ?_
    (hs.trans (hn.small_fee hσ)) hj hy ht (hn.terminal hσ p.low he hy' hb)
  · intro l hl t hu _
    exact h.massSignal_deriv hw hm s₀ X (hl.2.trans q₁.bound) hu
  intro l hl t hu hv
  have hk := hl.2.trans q₁.bound
  exact h.massFeed_price hw hm s₀ X hk hu ha
    ((h.ordinary_mass s₀ X hk hu hi hx p hR hN).trans hn.small_mean) (hf l hl t hu hv)

end Room
end Gauge
end Critical.Shield.Method.Vary
