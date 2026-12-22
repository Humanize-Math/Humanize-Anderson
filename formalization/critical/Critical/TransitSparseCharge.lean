import Critical.TransitSparseBoard
import Critical.TransitSparseCarry
import Critical.TransitSparseJoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match






variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ


theorem primary_charge (hk : k ≤ endIndex) (hx : X.1 = 1) :
    let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
    Shot.Sparse.Principal (s.scheduled d.fit d.small hk) (h₀) v
      (Shot.Sparse.velocity (h₀) v (d.U hk X)) (d.charge hk X) := by
  let p := s.scheduled d.fit d.small hk
  apply Shot.Sparse.principal_of_block p (h₀) (d.charge_nn hk X) hx d.room (d.U hk X)
  · exact (d.U_mem hk X p.bound).aestronglyMeasurable
  · rw [charge, ENNReal.ofReal_toReal (d.charge_finite hk X)]
    exact le_rfl

/-- On each enlarged mesh the measured early bill of the original
board still bounds the second moment. This uses equality of the physical
potentials and of their two types of directional derivatives on this prefix. -/
theorem carried_charge (hk : k ≤ endIndex) (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (he : Prefix s t) (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (p : t.Shot (Real.log (rad k))) (hk' : Real.log (rad k) < -β*A) :
    let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
    Shot.Sparse.Principal p h v (Shot.Sparse.velocity h v (d.follow h hk X))
      (d.charge hk X) := by
  intro v
  let g := s.scheduled d.fit d.small hk
  refine he.carry (h₀) h d.room hw g p hk' v ?_ (d.primary_charge hk hx)
  rw [← d.follow_self hk X hx hu]
  filter_upwards [he.joint (h₀) h (g.early hk') (coord ((last)+1))] with z hz
  simp only [follow,Room.jointResponse,hz]

end Board
end Gauge
end Critical.Shield.Method.Vary
