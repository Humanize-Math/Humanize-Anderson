import Critical.TransitArcGreenConditional
import Critical.SpatialRestartGreenChance
import Critical.TangentSlotSignals
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenEventFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}

theorem raw_from_frozen (hs : d.DecisionSignals) {i : ℕ} (hi : i ≤ s.grid.k)
    (hc : (h₀).FrozenCells i χ c) : (h₀).RawCells i χ c := by
  intro l hl hb
  rw [show (h₀).mask l = (h₀).frozenMask l from funext (hs.mask (hl.trans_le hi))]
  exact hc l hl hb

theorem conditional_green_event (hs : d.DecisionSignals) (hj : j < endIndex)
    (hu : (rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ))
    (hc : (h₀).FrozenCells (ind (j+1)) χ c)
    (hr : ∀ l < ind (j+1), s.grid.t (ind (j+1)) ≤ A^1*s.grid.t (l+1) →
      max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) (p : PT)
    (y : UnitTorus) {D₀ : Set (ℕ → Ω)}
    (he : MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] D₀)
    (ht : ∀ x : UnitTorus, (ν₀).real (d.excessive hj κ x ∩ D₀) ≤ u*(ν₀).real D₀ + v) :
    let a := 2*((ind (j+1):ℝ)*(2*(A^(1+2:ℕ)+2)+1)^4)
    (ν₀).real (d.greenFailure hj κ p ∩ D₀) ≤
      (2*u+a*Real.exp (-χ*A))*(ν₀).real D₀ + (2*v+a*Real.exp (-c*A)) := by
  intro a
  let k := ind (j+1)
  have hk : k ≤ s.grid.k := (d.restart_level_open (k:=j+1) hj).le
  have ha := d.raw_from_frozen hs hk hc
  have hv (x : UnitTorus) : (ν₀).real ((d.greenVacant hj x)ᶜ ∩ D₀) ≤
      k*((2*(A^(1+2:ℕ)+2)+1)^4*(Real.exp (-χ*A)*(ν₀).real D₀ + Real.exp (-c*A))) := by
    refine le_trans ?_ ((h₀).conditional_quiet hk ha 1 x y he hr)
    refine measureReal_mono ?_
    rintro z ⟨hz,hD⟩
    exact ⟨fun h => hz (d.green_ball hj hu h),hD⟩
  rw [greenFailure, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
    Set.union_inter_distrib_right]
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (ht p.1) (ht p.2)))
    ((measureReal_union_le _ _).trans (add_le_add (hv p.1) (hv p.2)))).trans_eq ?_)
  dsimp only [a,k]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
