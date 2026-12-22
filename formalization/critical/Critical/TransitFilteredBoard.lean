import Critical.TransitSparseCharge
import Critical.TransitFilteredEarly
import Critical.TransitFilteredCeiling
import Critical.TransitFilteredCarry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem filtered_charge (hk : k ≤ endIndex) (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (he : Prefix s t) (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (p : t.Shot (Real.log (rad k))) (hk' : Real.log (rad k) < -β*A)
    (hc : Even.Capped ν₀ 128 (d.current hk hk X) C) :
    let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
    let T z := Shot.sandwich (h.contact p.bound p.arc) z v.2.1
      (Shot.Sparse.velocity h v (d.follow h hk X) (t.grid.firstFace (Real.log (rad k))) z)
    Shot.Sparse.FilteredCost ((ν₀).restrict (h.safe (t.grid.firstFace (Real.log (rad k)))))
      (Shot.warm_pos (h.contact p.bound p.arc).positive) T C (d.charge hk X/(h.contact p.bound p.arc).S^3) := by
  intro v T
  let g := s.scheduled d.fit d.small hk
  have hp := Shot.Sparse.filtered_of_block g (h₀) (d.charge_nn hk X) hx d.room (d.U hk X)
    (d.U_mem hk X g.bound).aestronglyMeasurable (by
      rw [charge, ENNReal.ofReal_toReal (d.charge_finite hk X)]
      exact le_rfl) hc
  refine he.filtered (h₀) h d.room hw g p hk' v ?_ hp
  rw [← d.follow_self hk X hx hu]
  filter_upwards [he.joint (h₀) h (g.early hk') (coord ((last)+1))] with z hz
  simp only [follow,Room.jointResponse,hz]

end Board
end Gauge
end Critical.Shield.Method.Vary
