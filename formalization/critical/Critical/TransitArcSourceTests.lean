import Critical.TransitArcSourceFlow
import Critical.TransitArcSourceLimit
import Critical.TransitArcSourceTime

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Wide Early meanSize tangentSize pairSize)
local notation "H₀" => Tangent.Origin.root N

def SourceTests (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) (L : Coordinates.Kinetic)
    (r y N σ : ℝ) :=
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y), ∀ t ∈ g.grid.arc n, t ∈ Icc r y →
    Cubic.Feed.Means law₀ t (h.records s₀ X n t) L (meanSize (Tangent.Origin.root N))
      (tangentSize (Tangent.Origin.root N) σ) ∧
    Cubic.Feed.Covariances law₀ (Readout.reference h.data) t (h.records s₀ X n t) L
      (pairSize N σ r t)

variable {h} {s₀ : ℝ} {X : Bloc}

theorem SourceTests.endpoint (e : h.SourceTests s₀ X L r y N σ)
    (hn : Wide N) (hL : ‖L‖ ≤ σ)
    {n : ℕ} (hj : n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y))
    {t : ℝ} (ht : t ∈ g.grid.arc n) (hr : t ∈ Icc r y) :
    ‖h.massAdjust s₀ X L n t‖ ≤ driftScale N σ :=
  (h.massAdjust_bound (e n hj t ht hr).1).trans
    (Cubic.Feed.mean_price (by linarith only [hn.2.1]) (norm_nonneg _) hL)

include hw in
theorem SourceTests.point (e : h.SourceTests s₀ X L r y N σ) (hm : MovingProbes m)
    (hn : Wide N) (hM : N ≤ M) (he : Cubic.Feed.Early β M) (hl : y ≤ -β*M)
    (hy : g.Shot y) (hL : ‖L‖ ≤ σ)
    {n : ℕ} (hj : n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y))
    {t : ℝ} (ht : t ∈ g.grid.arc n) (hr : t ∈ Icc r y) :
    ‖h.kineticForce s₀ X n t - h.massRate s₀ X L n t‖ ≤ driftRate N σ r t := by
  have hp := zero_lt_one.trans_le hn.1
  have hx := (he.small _ (hr.2.trans hl)).trans (one_div_le_one_div_of_le hp hM)
  have hc := hx.trans ((div_le_one hp).mpr hn.1)
  have hσ := (norm_nonneg _).trans hL
  obtain ⟨hb,hf⟩ := e n hj t ht hr
  have hh : 0 < H₀ := by linarith only [hn.2.1]
  exact (h.adjusted_bound hw hm s₀ X (hj.2.trans hy.bound) ht hc
    (by unfold pairSize; positivity) hb hf).trans
      (hn.price (Alarm.Mass.pos t).le hx (norm_nonneg _) hL)

end Room
end Gauge
end Critical.Shield.Method.Vary
