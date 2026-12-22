import Critical.TangentFlowRecords
import Critical.TangentFlowSourceMean
import Critical.TransitArcMeanRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def kineticTrace (s₀ : ℝ) (X : Bloc) (n : ℕ) (u : ℝ) :=
  Match.project (Cubic.paired law₀ (h.records s₀ X n u))

def kineticForce (s₀ : ℝ) (X : Bloc) (n : ℕ) (u : ℝ) :=
  Match.project (Cubic.force law₀ (Readout.reference h.data) u (h.records s₀ X n u))

include hw in
theorem kineticTrace_deriv (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    {n : ℕ} (hn : n ≤ g.grid.k) (hu : u ∈ g.grid.arc n) :
    HasDerivAt (h.kineticTrace s₀ X n) (h.kineticForce s₀ X n u) u := by
  refine Cubic.projected_deriv (U:=fun z => Cubic.paired law₀ (h.records s₀ X n z))
    (f:=Cubic.force law₀ (Readout.reference h.data) u (h.records s₀ X n u)) ?_
  intro k
  exact (h.active hn hu).paired_deriv (h.safe_meas hn)
    (h.finite_jet hw hn (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hn hu) k

theorem kineticTrace_row (q₀ : g.Shot y) (s₀ : ℝ) (X : Bloc) :
    h.kineticTrace s₀ X (g.grid.firstFace y) y = q₀.kineticRow h hw s₀ X := by
  have he : Cubic.paired law₀ (h.records s₀ X (g.grid.firstFace y) y) =
      q₀.pairedSymbol h hw s₀ X := by
    rw [q₀.records_eq,Shot.pairedSymbol_apply,Cubic.paired]
    refine congrArg TwoLoop.Return.Difference.Fourth.even (funext fun k => ?_)
    exact q₀.marginal_spectrum h hw s₀ X k
  rw [kineticTrace,he,q₀.symbol_project]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
