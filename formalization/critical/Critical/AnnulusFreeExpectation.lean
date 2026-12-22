import Critical.AnnulusFreeCompensation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem centeredCurrent_zero (hj : j ≤ endIndex) (X : TangentV)
    (hb : d.RowBudget) (hT : Shot.transportStart β ≤ A) (hn : Real.exp 100 ≤ N) :
    Integrable (d.centeredCurrent hj X) ν₀ ∧
      (∫ z, d.centeredCurrent hj X z ∂ν₀) = 0 := by
  let p := s.scheduled d.fit d.small hj
  let a := d.motion hj X
  have he : level s N θ j ≤ endLevel := s.grid.first_le ((d.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))
  obtain ⟨e⟩ := a.swirls (d.fit.positive.le.trans d.fit.low)
  have hr : p.Transport (h₀) (a.response (level s N θ j)) :=
    ((e.earlier he).transports p hb).1
  obtain ⟨b,hk,_⟩ := hr.thermal hT (d.fit.price_bottom hn hj)
  have h₁ := (hk 0 (Or.inl rfl)).cancel

  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hU (z : ℕ → Ω) :
      d.U hj X (level s N θ j) z = c • a.response (level s N θ j) z := rfl
  let V := fun z => p.modeFunctional (h₀) 0 z (a.response (level s N θ j) z)
  have heq : d.centeredCurrent hj X = fun z => d.centeredForward hj X z - c * V z := by
    funext z
    rw [centeredCurrent,hU,map_smul,smul_eq_mul]
  let E := (h₀).safe (level s N θ j)
  let Y := d.rowVelocity hj X
  have hm : MeasurableSet E := (h₀).safe_meas p.bound
  have hy : IntegrableOn Y E (ν₀) :=
    (obs 0).integrable_comp (p.finite_forward (h₀) d.room (r₀) X)
  have hi := (integrable_indicator_iff hm).mpr hy
  have hx : Integrable (d.centeredForward hj X) ν₀ := hi.sub (integrable_const _)
  have hz : (∫ z, d.centeredForward hj X z ∂ν₀) = 0 := by
    change (∫ z, E.indicator Y z - (∫ t in E, Y t ∂ν₀) ∂ν₀) = 0
    rw [integral_sub hi (integrable_const _),integral_indicator hm,integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self]
  have hv : Integrable V ν₀ ∧ (∫ z, V z ∂ν₀) = 0 := h₁
  rw [heq]
  refine ⟨hx.sub (hv.1.const_mul _),?_⟩
  rw [integral_sub hx (hv.1.const_mul c),integral_const_mul,hv.2,hz,mul_zero,sub_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
