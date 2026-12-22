import PaperAlignment.PowerCrudeFreePhysicalPeak
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCovFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot FreeSum LinearFlow TwoLoop.Physical

private theorem field_product {T D V Z : ℝ} (ht : 2 ≤ T) (hd : 0 ≤ D)
    (hu : D ≤ T^4) (hv : V^2 ≤ T) (hz : 0 ≤ Z) (hl : Z ≤ T) :
    V*((D + D*Z*D)*V) ≤ T^11 := by
  have ht' : 1 ≤ T := by linarith only [ht]
  have hpos := zero_lt_one.trans_le ht'
  have hz' : D*Z*D ≤ T^9 := by
    refine le_trans (mul_le_mul (mul_le_mul hu hl hz (by positivity)) hu hd
      (by positivity)) ?_
    exact le_of_eq (by ring)
  have he : D ≤ T^9 := hu.trans (pow_le_pow_right₀ ht' (by decide : (4:ℕ) ≤ 9))
  have h : D + D*Z*D ≤ T^10 := by
    refine (add_le_add he hz').trans ?_
    rw [← two_mul,show T^10 = T*T^9 by ring]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  calc
    _ = V^2*(D+D*Z*D) := by ring
    _ ≤ T*T^10 := mul_le_mul hv h (by positivity) hpos.le
    _ = _ := by ring

theorem rowPotential_bound (hj : j ≤ endIndex) (ha : s.Account (Real.exp (2*A))) :
    Measurable (d.rowPotential hj) ∧ ∀ z, ‖d.rowPotential hj z‖ ≤ Real.exp (22*A) := by
  let a := d.site hj
  let p := s.scheduled d.fit d.small hj
  let D := q.setup.potential/s.startTime
  have hd : 0 ≤ D := div_nonneg q.setup.bound s.startTime_pos.le
  have he : d.rowPotential hj = fun z => -Tangent.Match.constantMode a z :=
    funext fun z => congrArg Neg.neg (p.mode_eq 0 (h₀) z)
  have hV := fun z => (h₀).bounded p.bound (restore W z)
  have hz : a.S ≤ 1 := under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hg := q.beta
  have ht := a.positive
  have hl : a.S/β ≤ Real.exp (2*A) :=
    (div_le_div_of_nonneg_right hz hg.le).trans
      ((one_div_le_one_div_of_le (half_pos hg) (half_le_self hg.le)).trans ha.gap)
  rw [he]
  refine ⟨(Tangent.Match.constant_bound a hd hV).1.neg,?_⟩
  intro z
  rw [norm_neg,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (e₀) (a.field z (e₀))).trans
    ((mul_le_mul_of_nonneg_left (a.field_bound hd hV (e₀) z) (norm_nonneg _)).trans ?_))
  refine (field_product (by linarith only [ha.large] : 2 ≤ Real.exp (2*A)) hd ha.spread ha.mode
    (by positivity) hl).trans_eq ?_
  rw [←Real.exp_nat_mul]
  push_cast
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
end
