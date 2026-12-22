import Critical.TangentThermalSeedPrices
import Critical.TangentFlowSensor
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalGateStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


def pastRate (hi : i ≤ endIndex) (X : TangentV) (k : ℕ) (z : Z₀) :=
  (h₀).maskRate k z (forward (r₀) w.2.1.2.1 X) (d.supplied X hi k z)

/-- The change of potential along a fixed, already selected noise direction
is the sum of the insertions differentiated in this same direction. -/
theorem past_sum (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ s.grid.k) (hil : indices i ≤ l) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l →
      d.supplied X hi l z - d.force hi hi X z =
        ∑ k ∈ Finset.Ico (indices i) l, s.update k (d.pastRate hi X k z) := by
  let r := d.motion hi X
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let v := forward (r₀) w.2.1.2.1 X
  have he : ∀ᵐ z ∂ν₀, ∀ k, indices i ≤ k → k < l → z ∈ (h₀).safe (k+1) →
      d.supplied X hi (k+1) z - d.supplied X hi k z =
        s.update k (d.pastRate hi X k z) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ae_all_iff.mpr fun hk' => ?_
    have hoff : r.off (k+1) := by
      refine (d.motion_off hi X _).mpr ?_
      exact fun j hj => Nat.lt_succ_of_le ((d.level_le hi hj.le h).trans hk)
    exact r.aligned c d.room (hk'.trans_le hl) (by linarith only [s.large]) hoff v
  filter_upwards [he] with z hz
  intro hs
  rw [←d.supplied_level,←Finset.sum_Ico_sub (fun k => d.supplied X hi k z) hil]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hb,hk'⟩ := Finset.mem_Ico.mp hk
  exact hz k hb hk' (Shot.later_safe (h₀) hk' hs)

theorem updated_direction (hi : i ≤ endIndex) (hj : j ≤ endIndex) (X : TangentV)
    (l : ℕ) (z : Z₀) :
    d.supplied X hj l z - d.supplied X hi l z =
      ((Shot.factor A (r₀) w.2.1.2.1 X:ℝ):ℂ) •
        ((d.motion hi X).response l z - (d.motion hj X).response l z) := by
  simp only [supplied, Room.correctedJet, smul_sub]
  abel

end Board
end Gauge
end Critical.Shield.Method.Vary
