import PaperAlignment.PowerLensMildMotion
import PaperAlignment.PowerLensUniformLinear
import PaperAlignment.EarlierBriefSlot
/-! Raw noise localization of a tangent entry at a short positive heat ratio. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefReplicaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3800000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance briefReplicaSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance briefReplicaBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)





open Shot
local notation "PT" => UnitTorus × UnitTorus

set_option Elab.async false
variable {τ : ℝ} (hτ : 0 < τ) {p : ℕ} {t : ℝ}
theorem brief_replica (h : Regime C N θ) (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV)
    (hw : w ∈ Plate β J A) (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    {S : ℝ} (hs : (Real.exp t)^2 ≤ S) (ht' : rad k ≤ Real.sqrt S)
    (hr : Cubic.Warm.zone N (nearThreshold m φ M) θ S ≤ R)
    (hL : (20*m.dependency)*A*Real.exp t ≤ R) (x : PT)
    {ρ E L : ℝ} (hh : BriefSlot ((h₀).contact hl.le ht) hτ ρ L E)
    (hd : dist x.1 x.2 ≤ 32769*ρ) (hd' : ρ + dist x.1 x.2 ≤ R/5)
    (hH : 0 < H) :
    ∀ᵐ z ∂twins W (testing R x.1),
      z.1 ∈ (h₀).safe l → z.2 ∈ (h₀).safe l →
      ‖d.shortRowEntry hτ hk X hl.le ht x z.1 - d.shortRowEntry hτ hk X hl.le ht x z.2‖ ≤
        4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
          (‖d.driver hk X l z.1‖ + ‖d.driver hk X l z.2‖)) := by
  filter_upwards [d.mirror h hθ hk X hw hl ht hs ht' hr hL x.1] with z hz hz₁ hz₂
  have move (y : UnitTorus) (hy : dist x.1 y ≤ dist x.1 x.2)
      (u : Dᵣ) (hu' : Inside (u:H₀) y ρ) : Inside (u:H₀) x.1 (R/5) := by
    filter_upwards [hu'] with v hv'
    intro he
    apply hv'
    intro hq
    apply he
    rw [dist_comm] at hy
    exact (dist_triangle v y x.1).trans
      ((add_le_add (show dist v y ≤ ρ from hq) hy).trans hd')
  refine hh.report_east (x:=x.1) (y:=x.2) (z:=z.2) (z':=z.1)
    (forward (r₀) w.2.1.2.1 X).2.1 (d.driver hk X l z.2) (d.driver hk X l z.1) hH ?_ ?_ ?_
  · intro _ u hu
    apply (show s.potentialAt l w z.1 (u:H₀) = s.potentialAt l w z.2 (u:H₀) →
        ((h₀).contact hl.le ht).b.V z.1 (u:H₀) = ((h₀).contact hl.le ht).b.V z.2 (u:H₀) by
      rw [(h₀).potential,(h₀).potential]; exact fun h => h)
    apply hz.1
    rcases hu with hu|hu
    · exact move x.1 (by rw [dist_self];exact dist_nonneg) u hu
    exact move x.2 le_rfl u hu
  · intro u v _ hv
    rw [hz.2 hz₁ hz₂ (v:H₀) (move x.2 le_rfl v hv)]
  exact fun h => (not_lt_of_ge hd h).elim




end Board
end Gauge
end Critical.Shield.Method.Vary
end