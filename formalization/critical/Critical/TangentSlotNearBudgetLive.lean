import Critical.TangentSlotNearSpend
import Critical.TangentSlotNearLag
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearBudgetLiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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

local instance slotNearBudgetLiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearBudgetLiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




theorem transfer_budget (a : LensCharges q) (hθ : 0 < θ) (o : ℕ) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A g H S t R Y ρ F : ℝ}, 1 ≤ N → N ≤ A → A ≤ 2*N →
      1 ≤ g*A → 0 ≤ H → 0 < S → Real.exp t ≤ 1 → S ≤ (Real.exp t)^2 →
      S⁻¹ ≤ Real.exp A^6 → (Real.exp t)^2/S ≤ A^o → 0 ≤ Y →
      Y ≤ Real.exp (a.κ/12000*N^(θ/2))*H →
      1 ≤ F → ρ ≤ a.κ/6000 → Cubic.Warm.zone N F θ (radiusTime t) ≤ R →
      transferCost a A c H S t Y R ≤
        insertionRate N*g^2*H/(radiusTime t)^3/8*Cubic.Warm.loss N ρ F (radiusTime t) R/8 := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (error_small a c)
  filter_upwards [eventually_ge_atTop A₀,leg_small a hθ o]
    with N hn' h₁ A g H S t R Y ρ F hn hl hu hg hH hS ht hSt hi hS' hY hy hF hρ hz
  have he := h₀' A (hn'.trans hl) (R:=R) (ρ:=ρ) (F:=F) hn hl hg hH hS hSt
    (pow_le_one₀ (Real.exp_pos _).le ht) hi
  have hb := h₁ hn hl hu hg hH hS (Real.exp_pos t) hS' hY hy hF hρ hz
  unfold transferCost radiusTime
  exact (add_le_add he hb).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
