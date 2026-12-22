import Critical.AnnulusPointRestart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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
local notation "Z" => ℕ → Ω

def site (hj : j ≤ endIndex) : Contact (ℕ → Ω) β :=
  let p := s.scheduled d.fit d.small hj
  (h₀).contact p.bound p.arc

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem site_matrix (hj : j ≤ endIndex) :
    (d.site hj).a.ω = matrixSymbol (h₀).data.G := rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem site_time (hj : j ≤ endIndex) : (d.site hj).S = rad j ^ 2 := d.radius_time hj

def seedEntry (hj : j ≤ endIndex) (X : TangentV) :=
  (s.scheduled d.fit d.small hj).expected (h₀) (r₀) X

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem seed_released (hj : j ≤ endIndex) (X : TangentV) :
    d.meanField j X = Reading.released (h₀).data.G (d.site hj).S (d.seedEntry hj X) := by
  simp only [meanField,min_eq_left hj]
  exact (s.scheduled d.fit d.small hj).paired_released (h₀) d.room (r₀) X

def force {k : ℕ} (_hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  (h₀).tangentJet (level s N θ j) z ((forward (r₀) w.2.1.2.1) X) - d.U hk X (level s N θ j) z

def current {k : ℕ} (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  (s.scheduled d.fit d.small hj).blockRow (h₀) (r₀) X (d.U hk X (level s N θ j)) z

theorem current_eq {k : ℕ} (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    d.current hj hk X z = Shot.sandwich (d.site hj) z ((forward (r₀) w.2.1.2.1) X).2.1 (d.force hj hk X z) := by
  unfold current force
  let V := (h₀).tangentJet (level s N θ j) z ((forward (r₀) w.2.1.2.1) X)
  let U := d.U hk X (level s N θ j) z
  let a := d.site hj
  change Shot.sandwich a z ((forward (r₀) w.2.1.2.1) X).2.1 V +
      (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (U * a.G z)) = Shot.sandwich a z ((forward (r₀) w.2.1.2.1) X).2.1 (V-U)
  rw [Shot.sandwich,Shot.sandwich,sub_mul,←add_sub_assoc,mul_sub,smul_sub,
    Complex.ofReal_neg,neg_smul,neg_smul,sub_neg_eq_add]

end Board
end Gauge
end Critical.Shield.Method.Vary
