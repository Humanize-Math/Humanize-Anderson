import Critical.TransitArcSourceMesh
import Critical.TransitArcSourceTests
import Critical.TransitArcSourceTotal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceCompareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Wide Early)
variable {h} {s₀ : ℝ} {X : Bloc}

theorem SourceTests.compare (e : h.SourceTests s₀ X L r y N σ)
    (hm : MovingProbes m) (hn : Wide N) (hM : N ≤ M) (he : Cubic.Feed.Early β M) (hl : y ≤ -β*M)
    (hs : MassSwitchLaw W φ m B M) (hi : MeanPath.Interior (g.sample x) P R u)
    (hx : Trajectory.Body.Safe β J M x)
    (q₀ : g.Shot r) (q₁ : g.Shot y) (hr : -3*N ≤ r) (hy : r ≤ y) (ht : y ≤ 0)
    (hL : ‖L‖ ≤ σ) (hd : δ < 1/200)
    (hj : Cubic.jumps g.grid.logPoint (h.kineticTrace s₀ X)
      (g.grid.firstFace r) (g.grid.firstFace y) ≤ driftScale N σ) :
    ‖q₁.kineticRow h hw s₀ X - q₀.kineticRow h hw s₀ X‖ ≤ N^(-(2*δ))*σ/64 := by
  have hk := g.grid.first_le (hy.trans q₁.arc.2)
  rw [← h.kineticTrace_row hw q₀,← h.kineticTrace_row hw q₁]
  refine le_trans (Cubic.mesh_subtract (Y:=h.kineticTrace s₀ X)
    (F:=h.kineticForce s₀ X) (U:=h.massAdjust s₀ X L) (W:=h.massRate s₀ X L)
    g.grid.logPoint_mono q₀.arc q₁.arc hy hk (drift_deriv N σ r) ?_) ?_
  · intro l hh t ha hb
    have hc := hh.2.trans q₁.bound
    exact ⟨h.kineticTrace_deriv hw hm s₀ X hc ha,
      h.massAdjust_deriv hw hm s₀ X L hc ha,e.point hw hm hn hM he hl q₁ hL hh ha hb⟩
  have hm' := hs (t:=s₀) (i:=g.grid.firstFace r) h X hi hx hw q₁ hl hn.1 hM hL
  have h₀ := e.endpoint hn hL ⟨le_rfl,hk⟩ q₀.arc (left_mem_Icc.mpr hy)
  have h₁ := e.endpoint hn hL ⟨hk,le_rfl⟩ q₁.arc (right_mem_Icc.mpr hy)
  refine le_trans ?_ (adjusted_price hn.1 (by linarith only [hn.2.1]) ((norm_nonneg _).trans hL)
    hd hr ht)
  linarith only [hj,hm',h₀,h₁]

end Room
end Gauge
end Critical.Shield.Method.Vary
