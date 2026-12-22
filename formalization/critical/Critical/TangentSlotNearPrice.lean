import Critical.TangentSlotNearArc
import Critical.TangentThermalReading
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot
theorem live_budget (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (p : Ends)
    {F : ℝ} (h : Capped ((ν₀).restrict ((h₀).safe (indices i))) 128
      (pulseChange (d.site hi) 0 (d.changeResponse X hi hk (indices i)) p)
      (F/(d.site hi).S^3)) :
    Capped ((ν₀).restrict ((h₀).safe (indices i))) 128
      (fun z => Reading.report (d.site hi).positive (d.current hi hk X z) p)
      (d.charge hi X+F) := by
  let a := d.site hi
  have ha := (d.site hi).positive
  obtain ⟨V,_,hv,hp⟩ := d.charged_version hi X
  obtain ⟨Y,hY,hy⟩ := h
  have h₁ := (hp p).add (hY.scale (a.S^3)) (by decide)
  rw [Real.norm_of_nonneg (pow_nonneg ha.le _),
    mul_div_cancel₀ _ (pow_pos ha 3).ne'] at h₁
  refine ⟨_,h₁,?_⟩
  filter_upwards [hv,hy] with z hz hyz
  rw [d.live_report hi hk X p z]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,hz]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ha.le 3)]
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ha.le 3)]
    exact mul_le_mul_of_nonneg_left hyz (pow_nonneg ha.le _)

end Board
end Gauge
end Critical.Shield.Method.Vary
