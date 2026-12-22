import Critical.TransitArcSourceMarked
import Critical.TransitArcBackEstimate
import Critical.TransitArcBackRow
import Critical.TransitArcBackClosing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M

def BackTests (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) (L : Coordinates.Kinetic)
    (r y N σ : ℝ) :=
  (∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ t ∈ g.grid.arc n,
    t ∈ Icc r (endTime) →
      Cubic.Feed.ZeroTest law₀ t (h.records s₀ X n t) (tangentSize (Tangent.Origin.root N) σ)) ∧
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y), ∀ t ∈ g.grid.arc n, t ∈ Icc r y →
    let V := h.records s₀ X n t
    let G := tangentSize (Tangent.Origin.root N) σ
    (∀ k, Low k → ‖Cubic.Feed.B law₀ V k + (metricSymbol L k : ℂ) - Cubic.Feed.B law₀ V 0‖ ≤ G) ∧
    Covariances law₀ (Readout.reference h.data) t V L (pairSize N σ r t)

variable {h} {s₀ : ℝ} {e : State}

include hw in
theorem BackTests.source
    (d : h.BackTests s₀ (readingVelocity s₀ x.2.1 e) L r y N σ)
    (h₀ : OrdinaryLaw W φ m B J R N) (hm : MovingProbes m) (p : Fit N M θ)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₀ : g.Shot y) (hy : y ≤ -(2*β)*M) (q₁ : g.Shot (endTime))
    (hn : Cubic.Feed.Wide N) (he : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N) (hσ : 0 ≤ σ) (ht : 0 < s₀)
    (hc : g.TerminalControl x e (Real.exp (β/2*M)*σ))
    (hs : Cubic.Feed.fees g.grid.logPoint (h.massSignal s₀ (readingVelocity s₀ x.2.1 e))
      (g.grid.firstFace r) (g.grid.firstFace (endTime)) ≤ σ/N) :
    h.SourceTests s₀ (readingVelocity s₀ x.2.1 e) L r y N σ := by
  let X := readingVelocity s₀ x.2.1 e
  have hb : radiusTime (endTime)*‖h.massSignal s₀ X (g.grid.firstFace (endTime)) (endTime)‖ ≤
      Real.exp (β/2*M)*σ := by
    rw [show X = readingVelocity s₀ x.2.1 e from rfl,h.signal_physical hw q₁ ht]
    exact hc h hw q₁
  have hy' : y ≤ endTime := hy.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.beta]) g.pos.le)
  have hk := g.grid.first_le (hy'.trans q₁.arc.2)
  refine MarkedTests.source ?_ h₀ p hi hx q₀ hy
  intro n hn' t ht' hu
  exact ⟨h.backwards_zero hw hm p hi hx hn he hR hN hσ q₁ s₀ X d.1 hs hb
    ⟨hn'.1,hn'.2.trans hk⟩ ht' ⟨hu.1,hu.2.trans hy'⟩ (hu.2.trans hy),d.2 n hn' t ht' hu⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
