import Critical.TangentSlotNearFinish
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearLinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearLinearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearLinearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




/-- The factor in the radius is linear in the UV time, even at the last
shortened step. Only the known range of the Gaussian motion is added. -/
theorem linear_twin (hd : DecisionJets W φ m B) (h : Regime C N θ)
    (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV) (hw : w ∈ Plate β J A)
    (hi : i < s.grid.k) {S F : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : s.grid.t i ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (hL : (20*m.dependency)*A*Real.sqrt S ≤ R) (x : UnitTorus) (v : Input) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
        ∀ u : H₀, Inside u x (R/5) →
          (h₀).tangentJet i z.1 v u = (h₀).tangentJet i z.2 v u ∧
          (d.motion hk X).response i z.1 u = (d.motion hk X).response i z.2 u) := by
  obtain ⟨_,hr',hp⟩ := d.near_base hw hθ hi
    ((d.fit.site_le h (Nat.zero_le k) hk).trans ht) hs hF hr
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  have hb : (cost₀) ≤ m.dependency*A*Real.sqrt S := by
    have := m.dependency_pos
    have := s.pos
    cases i with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ i =>
      refine (m.cost_bound s.grid (zero_lt_one.trans_le hn) i (Nat.lt_of_succ_lt hi)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le s.pos.le) m.dependency_pos.le)
        (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (mul_pos m.dependency_pos s.pos).le
  refine d.near_twin hd h hθ hk X hw hi ht hF hr x v (by positivity) ?_
  linarith only [hp i le_rfl,hb,hL]

end Board
end Gauge
end Critical.Shield.Method.Vary
