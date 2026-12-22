import PaperAlignment.ShapeSolveThird

/-! Restarting a tangent with arbitrary incoming potential, including the shape insertion. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open Radii TwoLoop.Return.Difference
open Lifts (MatrixData)
open scoped ENNReal FixedMass
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A C θ g H a b : ℝ} {j : ℕ}
local notation "Bloc" => Velocity MatrixData
local notation "PT" => UnitTorus × UnitTorus
local notation "rad" => Tangent.Radii.radius N A θ
local notation "last" => Tangent.Radii.count N A θ

namespace Sensor
variable (d : Sensor μ N A θ) {v : Bloc}

open Trajectory.FirstContact RealAxis
open Shield.Method.Vary.Gauge.Shot (sandwich)
open Shield.Method.Vary.Gauge.Board (PointRoom)
local notation "Op" => UnitTorusOperator

/-- Both insertions are computed with the motion prescribed at the upper face.
In particular the lower input may differ from the tangent recorded one step earlier. -/
structure Pair (d : Sensor μ N A θ) (v : Bloc) (j : ℕ) where
  β : ℝ
  top : Contact Ω β
  low : Contact Ω β
  same : top.a = low.a
  matrix : top.a.ω = matrixSymbol d.G
  upper : top.S = rad (j+1) ^ 2
  lower : low.S = rad j ^ 2
  tangent : Trajectory.Body
  insertion : Ω → Op
  incoming : Ω → Op
  sample : ∀ x z, d.sample (j+1) v x z =
    Reading.report top.positive (sandwich top z tangent (insertion z)) x

variable {d}
namespace Pair
variable (p : d.Pair v j)

def past (z : Ω) := sandwich p.low z p.tangent (p.incoming z)
def moved (x : PT) (z : Ω) :=
  Reading.report p.top.positive (Reading.carry p.top p.low
    (p.past z - Reading.projected (d.expected j v))) x
def drift (x : PT) (z : Ω) := Reading.drift p.top p.low z (p.past z) x
def jump (x : PT) (z : Ω) := Reading.jump p.top z (p.insertion z - p.incoming z) x
def change (x : PT) :=
  Reading.report p.top.positive (Reading.projected (d.expected (j+1) v) -
    Reading.carry p.top p.low (Reading.projected (d.expected j v))) x

theorem restart (hj : j < last) (x : PT) (z : Ω) :
    d.sample (j+1) v x z - d.center (j+1) hj v x =
      p.moved x z + p.drift x z - p.jump x z - p.change x := by
  have he : p.top.b.ref.D = p.low.b.ref.D :=
    p.top.principal.trans ((congrArg HeatSymbol.D p.same).trans p.low.principal.symm)
  have hc : d.center (j+1) hj v x =
      Reading.report p.top.positive (Reading.projected (d.expected (j+1) v)) x := by
    unfold center
    simp only [p.upper]
  rw [hc,p.sample,Reading.entry_restart p.top p.low z he p.same]
  unfold moved change drift jump past
  rw [Reading.carry_sub,Reading.report_sub,Reading.report_sub]
  abel

end Pair

end Sensor
end Critical.Tangent.Match.ShapeSolve
