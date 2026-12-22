import Critical.AnnulusFreeDirections
import Critical.AnnulusFreeFunctional

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlEveryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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




open FreeSum LinearFlow TwoLoop.Physical
attribute [local instance] Room.dual

theorem row_noise_zero (hj : j ≤ endIndex) (X : TangentV) (hb : d.RowBudget) (L : Op →L[ℝ] ℝ) :
    let F z := L (rowArm (d.site hj) z (d.U hj X (level s N θ j) z))
    Integrable F ν₀ ∧ (∫ z, F z ∂ν₀) = 0 := by
  intro F
  let p := s.scheduled d.fit d.small hj
  let a := d.motion hj X
  have he : level s N θ j ≤ endLevel := s.grid.first_le ((d.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))
  obtain ⟨e⟩ := a.swirls (d.fit.positive.le.trans d.fit.low)
  have hr : p.Transport (h₀) (a.response (level s N θ j)) :=
    ((e.earlier he).transports p hb).1
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let b := d.site hj
  let V := a.response (level s N θ j)
  let T := Shot.MotionData.charge (U:=V) b.G
  have hu : Integrable (fun z => L (T z)) ν₀ ∧ (∫ z, L (T z) ∂ν₀) = 0 :=
    hr.linear_cancel L
  let r₁ := -((b.base^2)⁻¹ * c)
  have heq : F = fun z => r₁ * L (T z) := by
    funext z
    rw [← smul_eq_mul,← map_smul]
    change L ((((b.base^2)⁻¹:ℝ):ℂ) • (b.G z * ((c • V z) * b.G z))) =
      L ((-((b.base^2)⁻¹ * c)) • (-(b.G z*V z*b.G z)))
    rw [smul_mul_assoc,mul_smul_comm,neg_smul,smul_neg,neg_neg,mul_smul,
      mul_assoc (b.G z)]
    exact congrArg L (IsScalarTower.algebraMap_smul ℂ ((b.base^2)⁻¹) _)
  rw [heq,integral_const_mul,hu.2,mul_zero]
  exact ⟨hu.1.const_mul _,rfl⟩

theorem row_direction_zero (hj : j ≤ endIndex) (X : TangentV) (hb : d.RowBudget)
    (L : Op →L[ℝ] ℝ) :
    Integrable (fun z => L (d.rowDirection hj X z)) ν₀ ∧
      (∫ z, L (d.rowDirection hj X z) ∂ν₀) = 0 := by
  let p := s.scheduled d.fit d.small hj
  let E := (h₀).safe (level s N θ j)
  let Y := fun z => p.forwardMap (h₀) (r₀) z X
  let V := fun z => rowArm (d.site hj) z (d.U hj X (level s N θ j) z)
  have hs : MeasurableSet E := (h₀).safe_meas p.bound
  have hv : Integrable (fun z => L (V z)) ν₀ ∧ (∫ z, L (V z) ∂ν₀) = 0 :=
    d.row_noise_zero hj X hb L
  have hi : Integrable (E.indicator Y) ν₀ :=
    (integrable_indicator_iff hs).mpr (p.finite_forward (h₀) d.room (r₀) X)
  let Z := fun z => (E.indicator Y z) - ∫ b in E, Y b ∂ν₀
  have hz : Integrable Z ν₀ := hi.sub (integrable_const _)
  have hh : (∫ z, L (Z z) ∂ν₀) = 0 := by
    rw [L.integral_comp_comm hz]
    unfold Z
    rw [integral_sub hi (integrable_const _),integral_indicator hs,integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self,map_zero]
  change Integrable (fun z => L (Z z+V z)) ν₀ ∧ (∫ z, L (Z z+V z) ∂ν₀) = 0
  simp only [map_add]
  have hi' := L.integrable_comp hz
  rw [integral_add hi' hv.1,hh,hv.2,add_zero]
  exact ⟨hi'.add hv.1,rfl⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
