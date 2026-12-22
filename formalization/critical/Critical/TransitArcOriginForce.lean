import Critical.TransitArcOriginMesh
import Critical.TransitArcOriginProfile
import Critical.TransitArcOriginFlow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginForceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure ForceBounds (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) (r y N σ : ℝ) : Prop where
  continuous : ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y),
    ∀ t ∈ g.grid.arc n, t ∈ Icc r y →
      ‖h.kineticForce s₀ X n t‖ ≤ driftRate N σ r t
  switches : Cubic.jumps g.grid.logPoint (h.kineticTrace s₀ X)
    (g.grid.firstFace r) (g.grid.firstFace y) ≤ driftScale N σ

variable {h}

theorem ForceBounds.compare {s₀ : ℝ} {X : Bloc}
    (e : h.ForceBounds s₀ X r y N σ) (hm : MovingProbes m)
    (q₀ : g.Shot r) (q₁ : g.Shot y) (hr : -3*N ≤ r) (hy : r ≤ y) (ht : y ≤ 0)
    (hn : 1 ≤ N) (hx : 320 ≤ Tangent.Origin.root N) (hs : 0 ≤ σ) (hd : δ < 1/200) :
    ‖q₁.kineticRow h hw s₀ X - q₀.kineticRow h hw s₀ X‖ ≤ N^(-(2*δ))*σ/64 := by
  have hj := g.grid.first_le (hy.trans q₁.arc.2)
  rw [← h.kineticTrace_row hw q₀,← h.kineticTrace_row hw q₁]
  refine le_trans (Cubic.mesh_price (Y:=h.kineticTrace s₀ X) (F:=h.kineticForce s₀ X)
    g.grid.logPoint_mono q₀.arc q₁.arc hy hj (drift_deriv N σ r) ?_) ?_
  · intro n hn t ht hxt
    exact ⟨h.kineticTrace_deriv hw hm s₀ X (hn.2.trans q₁.bound) ht,e.continuous n hn t ht hxt⟩
  exact (add_le_add le_rfl e.switches).trans (drift_price hn hx hs hd hr ht)

end Room
end Gauge
end Critical.Shield.Method.Vary
