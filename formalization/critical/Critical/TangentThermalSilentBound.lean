import Critical.TangentThermalSilentMask
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSilentBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

open scoped ComplexConjugate
local notation "ν" => (volume : Measure UnitTorus)
variable {x x' : UnitTorus}
local notation "Dᵣ" => UnitTorusDomain

private theorem clipped_slot {L K E H : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hH : 0 ≤ H) (hu : E ≤ L)
    {u v u' v' : UnitTorusL2} (T : UnitTorusOperator)
    (hf : ‖u‖ ≤ L) (hg : ‖v‖ ≤ L) (hf' : ‖u-u'‖ ≤ E) (hg' : ‖v-v'‖ ≤ E)
    (ht : ‖T‖ ≤ K*H) (hz : ⟪u',T v'⟫_ℂ = 0) : ‖⟪u,T v⟫_ℂ‖ ≤ 3*L*E*K*H := by
  have hp : ‖u'‖ ≤ 2*L := by
    refine le_trans (b:=‖u'-u‖ + ‖u‖) ?_ ?_
    · simpa only [sub_add_cancel] using norm_add_le (u'-u) u
    rw [norm_sub_rev,two_mul]
    exact add_le_add (hf'.trans hu) hf
  have he : ⟪u,T v⟫_ℂ = ⟪u-u',T v⟫_ℂ + ⟪u',T (v-v')⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right,hz,sub_zero,sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul hf' ((T.le_opNorm _).trans
          (mul_le_mul ht hg (norm_nonneg _) (mul_nonneg hK hH))) (norm_nonneg _) hE))
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul hp ((T.le_opNorm _).trans
          (mul_le_mul ht hg' (norm_nonneg _) (mul_nonneg hK hH))) (norm_nonneg _)
        (by positivity)))).trans_eq (by ring))

theorem silent_total_fee {L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (hu : E ≤ L)
    {u v u' v' : UnitTorusL2}
    (hf : ‖u‖ ≤ L) (hg : ‖v‖ ≤ L) (hf' : ‖u-u'‖ ≤ E) (hg' : ‖v-v'‖ ≤ E)
    (σ : ℝ) (V S : UnitTorusOperator) (hσ : 0 ≤ σ)
    (hz : ⟪u',(V+(σ:ℂ) • S) v'⟫_ℂ = 0) :
    ‖⟪u,V v⟫_ℂ‖ ≤ σ*‖⟪u,S v⟫_ℂ‖ + 3*L*E*(‖V‖+σ*‖S‖) := by
  have he : ‖V+(σ:ℂ) • S‖ ≤ (‖V‖+σ*‖S‖)*1 := by
    rw [mul_one]
    exact (norm_add_le _ _).trans_eq (by rw [_root_.norm_smul (σ:ℂ) S,Complex.norm_real,Real.norm_of_nonneg hσ])
  have ht := clipped_slot hL (by positivity) hE zero_le_one hu _ hf hg hf' hg' he hz
  rw [mul_one] at ht
  have hx : ⟪u,V v⟫_ℂ = ⟪u,(V+(σ:ℂ) • S) v⟫_ℂ - (σ:ℂ)*⟪u,S v⟫_ℂ := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_right,inner_smul_right,add_sub_cancel_right]
  rw [hx,add_comm (σ*‖⟪u,S v⟫_ℂ‖)]
  exact (norm_sub_le _ _).trans (add_le_add ht
    (by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hσ]))


end Board
end Gauge
end Critical.Shield.Method.Vary
