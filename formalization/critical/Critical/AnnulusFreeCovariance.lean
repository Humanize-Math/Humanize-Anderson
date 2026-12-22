import Critical.AnnulusFreeUniform
import Critical.AnnulusFreeAverages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlCouplingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularWhirlCouplingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlCouplingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical



open FreeSum LinearFlow TwoLoop.Physical

theorem row_identities (hj : j < endIndex) (X : TangentV) (ha : 1 ≤ A) [NeZero (ord)] :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ b : Response (ν₀) (ord) (D₀),
        b.Y = (fun i z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) →
        b.primitive = (fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z) →
        b.Identities (d.rowPotential hj.le) (d.rowFunctional hj.le) := by
  filter_upwards [d.row_identity hj X ha] with t ht
  intro b hY hP
  constructor
  · intro i
    simp only [hP,map_smul,smul_eq_mul]
    exact (ht i).1.const_mul _
  · intro i
    simp only [hY,mul_assoc]
    exact (ht i).2.1.const_mul _
  intro i
  simp only [hY,hP,map_smul,smul_eq_mul,mul_assoc,integral_const_mul,(ht i).2.2]

def rowVelocity (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  obs 0 ((s.scheduled d.fit d.small hj).forwardMap (h₀) (r₀) z X)

def centeredForward (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  ((h₀).safe (level s N θ j)).indicator (d.rowVelocity hj X) z -
    ∫ u in (h₀).safe (level s N θ j), d.rowVelocity hj X u ∂ν₀

theorem centeredForward_integral (hj : j ≤ endIndex) (X : TangentV) :
    Integrable (fun z => d.centeredForward hj X z * d.rowPotential hj z) ν₀ ∧
    -(load₀).b j X = 2*∫ z, d.centeredForward hj X z * d.rowPotential hj z ∂ν₀ := by
  let a := d.site hj
  let p := s.scheduled d.fit d.small hj
  let E := (h₀).safe (level s N θ j)
  let V := Tangent.Match.constantMode a
  let S := d.rowVelocity hj X
  have he : MeasurableSet E := (h₀).safe_meas p.bound
  have hS : IntegrableOn S E (ν₀) :=
    (obs 0).integrable_comp (p.finite_forward (h₀) d.room (r₀) X)
  have hW : IntegrableOn (fun z => V z * S z) E (ν₀) :=
    Tangent.Match.mixed (T:=p.forwardMap (h₀) (r₀)) (μ:=(ν₀).restrict E)
      a (div_nonneg q.setup.bound s.startTime_pos.le)
      (fun z => (h₀).bounded p.bound (restore W z)) (p.finite_forward (h₀) d.room (r₀)) X
  obtain ⟨hm,K,hK⟩ := Tangent.Match.constant_bound a
    (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun z => (h₀).bounded p.bound (restore W z))
  have hV : Integrable V ν₀ :=
    (integrable_const K).mono' hm.aestronglyMeasurable (.of_forall hK)
  let M := ∫ z in E, S z ∂ν₀
  have hx : (fun z => d.centeredForward hj X z * d.rowPotential hj z) =
      fun z => -(E.indicator (fun t => V t * S t) z - M * V z) := by
    funext z
    have hz : d.rowPotential hj z = -V z := congrArg Neg.neg (p.mode_eq 0 (h₀) z)
    rw [hz]
    change (E.indicator S z-M)* -V z = _
    by_cases h : z ∈ E <;> simp [h]
    ring
  rw [hx]
  have hi := (integrable_indicator_iff he).mpr hW
  refine ⟨(hi.sub (hV.const_mul _)).neg,?_⟩
  rw [physicalReadings,s.measure_variance d.fit d.small d.room _ hj,Shot.varianceRow_eq]
  change -(2*∫ z in E, (V z - ∫ u, V u ∂ν₀) * S z ∂ν₀) = _
  simp only [sub_mul]
  rw [integral_neg,integral_sub hi (hV.const_mul M),integral_indicator he,
    integral_sub hW (hS.const_mul _),integral_const_mul,integral_const_mul]
  unfold M
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
