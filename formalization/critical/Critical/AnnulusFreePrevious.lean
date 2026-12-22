import Critical.AnnulusEvenLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance adjacentAnnulusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

theorem request_previous (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j < endIndex) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    d.request p z.size x X j ≤ N^(1/100:ℝ) * d.request p z.size x X (j+1) := by
  intro z p
  have hn := h.ready.large
  have hu : p.A ≤ N^(1/100:ℝ) :=
    (le_self_pow₀ p.large (by decide : 10 ≠ (0:ℕ))).trans
      (z.small.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have ht := p.weight j hj.le
  have hv := p.weight (j+1) hj
  have hw := (le_mul_of_one_le_left ht.le z.factor).trans
    ((p.force j hj).trans (mul_le_mul_of_nonneg_right hu hv.le))
  have hh := d.request_pos p (show 0 ≤ z.size from by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hpos := zero_lt_one.trans_le hn
    positivity) x X hj.le
  unfold request at hh ⊢
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (nonneg_of_mul_nonneg_right hh ht)

end Board
end Gauge
end Critical.Shield.Method.Vary
