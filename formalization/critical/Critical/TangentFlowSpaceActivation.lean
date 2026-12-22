import Critical.TangentFlowSpaceJump
import Critical.AnnulusBallPlan
import Critical.TransitHeatFarActivation
import Critical.AnnulusBallStats

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpaceActivationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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

open Shot.Backheat Room Alarm.OffBall

theorem pulse_activity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {k}, k ≤ Tangent.Radii.count N A θ →
        d.room.self_of_nhds.Activation (Mesh.firstFace (Gauge.grid s)
          (Real.log (Tangent.Radii.radius N A θ k))) (Real.exp (-(1/50)*A)) := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (late_activation_sharp W φ m hB family hT hh hδ hβ hg)] with R h₅
  filter_upwards [h₅] with J h₈
  filter_upwards [h₈] with A ha N θ M s w d hp hs k hk
  let h := d.room.self_of_nhds
  let p := s.scheduled d.fit d.small hk
  let y := Real.log (Tangent.Radii.radius N A θ k)
  have hy : y ≤ -A/100 := d.radius_upper hk
  have hA := s.pos
  have hβ' := q.beta
  have hb : y ≤ -β*(A+1) := by
    refine hy.trans ?_
    linarith only [s.large,mul_le_mul_of_nonneg_right hβ (by linarith only [hA] : 0 ≤ A+1)]
  have hw : y ≤ -β*(-w.1) :=
    hb.trans (mul_le_mul_of_nonpos_left (hp.2.1.trans (add_le_add (Nat.floor_le hA.le) le_rfl)) (neg_nonpos.mpr hβ'.le))
  have hu₀ : s.BeforeShot w (-A/100) (2*R) := fun i hi t h ht =>
    (s.ratio_le w i t _).mpr (hs i hi t h ht.le)
  have hu₁ : s.BeforeShot w y (2*R) := fun i hi t h ht => hu₀ i hi t h (ht.trans_le hy)
  exact d.board_activation hk (ha s p h hp hu₁ d.room (h.before_cells hw))
end Board
end Gauge
end Critical.Shield.Method.Vary
