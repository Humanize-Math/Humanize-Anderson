import Critical.TransitFineCarry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Shot.Sparse

def FineCurrent (hk : k ≤ endIndex) (X : TangentV) : Prop :=
  FineEntries s w (h₀) (Real.log (rad k)) (d.current hk hk X)

theorem fine_current (hk : k ≤ endIndex) (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (he : Prefix s t) (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (p : t.Shot (Real.log (rad k))) (hk' : Real.log (rad k) < -β*A)
    (hf : d.FineCurrent hk X) :
    let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
    let T z := Shot.sandwich (h.contact p.bound p.arc) z v.2.1
      (Shot.Sparse.velocity h v (d.follow h hk X) (t.grid.firstFace (Real.log (rad k))) z)
    FineEntries t w h (Real.log (rad k)) T := by
  intro v T
  let g := s.scheduled d.fit d.small hk
  refine he.fine_entry (h₀) h d.room hw g p hk' v (U:=d.U hk X) ?_ ?_
  · rw [← d.follow_self hk X hx hu]
    filter_upwards [he.joint (h₀) h (g.early hk') (coord ((last)+1))] with z hz
    simp only [follow,Room.jointResponse,hz]
  intro u
  refine le_trans ?_ (hf u)
  apply eLpNorm_mono_ae
  filter_upwards [g.blockRow_eq (h₀) d.room hx (a:=r₀) (U:=d.U hk X (level s N θ k))]
    with z hz
  change _ ≤ ‖physicalHeatSmoothedKernel _
    (g.blockRow (h₀) (r₀) X (d.U hk X (level s N θ k)) z) u‖
  rw [hz]
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.neg_apply,inner_neg_right,norm_neg]
  exact le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
