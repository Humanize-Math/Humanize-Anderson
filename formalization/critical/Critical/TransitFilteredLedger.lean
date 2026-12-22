import Critical.TransitFilteredUp
import Critical.TransitFilteredRoute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {d} in
theorem FilteredRuns.assign {hk : k ≤ endIndex} {c : ℝ} (hd : d.FilteredRuns hk X J R n)
    (hJ : 0 < J) (hn : ⌊A⌋₊ = n) (hp : w ∈ Plate β J A) (hr : FilteredReady s C c J R)
    (hs : d.UnderControl c)
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    (hc : d.charge hk X ≤ 4*(1+C)*Real.exp (-6*A/25)) :
    d.AssignedTo hk X s R ∧
    (NearSite W φ m.half B J R A n w → ∀ t : Gauge W φ m.half B A, d.AssignedTo hk X t R) ∧
    (NearSite W φ m.half.half B J R A n w →
      ∀ t : Gauge W φ m.half.half B A, d.AssignedTo hk X t R) := by
  have hl : max A (n:ℝ) = A := max_eq_left (by rw [← hn]; exact Nat.floor_le s.pos.le)
  have he := hs hk hlo X hx hv
  refine ⟨hd.main.assign hx hv hlo hhi he hc hp (Prefix.refl s) hr.main,?_,?_⟩
  · intro hn t
    have hu := hn.plate hJ s.pos
    rw [hl] at hu
    exact (hd.first hn t).assign hx hv hlo hhi he hc hu (Prefix.half s t) hr.first
  intro hn t
  have hu := hn.plate hJ s.pos
  rw [hl] at hu
  exact (hd.second hn t).assign hx hv hlo hhi he hc hu
    ((Prefix.half s hr.middle.some).trans (Prefix.half _ t)) hr.second

end Board
end Gauge
end Critical.Shield.Method.Vary
