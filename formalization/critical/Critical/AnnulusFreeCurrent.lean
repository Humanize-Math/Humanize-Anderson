import Critical.AnnulusFreeBinding
import Critical.AnnulusPointDecompose

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlCurrentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularWhirlCurrentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlCurrentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
local notation "π₀" => coord (endLevel+1)

def rowArm (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) : Op →L[ℝ] Op where
  toFun T := (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))
  map_add' T U := by rw [add_mul,mul_add,smul_add]
  map_smul' c T := by rw [smul_mul_assoc,mul_smul_comm,smul_comm,RingHom.id_apply]
  cont := by fun_prop

def freeRowRate (l : ℕ) (z : ℕ → Ω) : D₀ →L[ℝ] Op :=
  (h₀).jointRate (π₀) l z

def rowTest (hj : j ≤ endIndex) (z : ℕ → Ω) : D₀ →L[ℝ] Op :=
  (rowArm (d.site hj) z).comp (d.freeRowRate (level s N θ j) z)

def stepDirection (hj : j < endIndex) (X : TangentV) (z : ℕ → Ω) (t : UnitTorus) :=
  (Shot.factor A (r₀) w.2.1.2.1 X) • d.twist hj X z t

theorem direction_integrable (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, Integrable (d.stepDirection hj X z) volume := by
  filter_upwards [d.whirl_integrable hj X] with z hz
  exact hz.smul (Shot.factor A (r₀) w.2.1.2.1 X)

theorem increment (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ l, d.U (k:=j+1) hj X l z - d.U hj.le X l z =
      d.freeRowRate l z (∫ t, d.stepDirection hj X z t) := by
  filter_upwards [d.whirl_average hj X] with z hz
  intro l
  let T := d.freeRowRate l z
  change (Shot.factor A (r₀) w.2.1.2.1 X) • T ((d.motion (k:=j+1) hj X).perturb.average volume z) -
    (Shot.factor A (r₀) w.2.1.2.1 X) • T ((d.motion hj.le X).perturb.average volume z) =
    T (∫ t, (Shot.factor A (r₀) w.2.1.2.1 X) • d.twist hj X z t)
  rw [← smul_sub,← map_sub,hz,integral_smul,map_smul]

theorem U_integral (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ l, d.U (k:=j+1) hj X l z - d.U hj.le X l z =
      ∫ t, d.freeRowRate l z (d.stepDirection hj X z t) := by
  filter_upwards [d.increment hj X,d.direction_integrable hj X] with z hz hi
  intro l
  exact (hz l).trans ((d.freeRowRate l z).integral_comp_comm hi).symm

def rowRoot (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  d.current hj hj X z - Reading.projected (d.seedEntry hj X)

theorem free_row_difference (hj : j < endIndex) (X : TangentV) (z : ℕ → Ω) :
    d.current (j:=j) (k:=j+1) hj.le hj X z - d.current hj.le hj.le X z =
      rowArm (d.site hj.le) z
        (d.U (k:=j+1) hj X (level s N θ j) z - d.U hj.le X (level s N θ j) z) := by
  rw [d.current_eq,d.current_eq]
  let a := d.site hj.le
  let v := (forward (r₀) w.2.1.2.1 X).2.1
  let V := (h₀).tangentJet (level s N θ j) z (forward (r₀) w.2.1.2.1 X)
  let T := d.U (k:=j+1) hj X (level s N θ j) z
  let U := d.U hj.le X (level s N θ j) z
  change Shot.sandwich a z v (V-T) - Shot.sandwich a z v (V-U) =
    (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * ((T-U)*a.G z))
  rw [Shot.sandwich,Shot.sandwich,← smul_sub,← mul_sub,add_sub_add_left_eq_sub,
    ← sub_mul,sub_sub_sub_cancel_left,Complex.ofReal_neg,neg_smul,← smul_neg,
    ← mul_neg,← neg_mul,neg_sub]

theorem current_integral (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, d.current (j:=j) (k:=j+1) hj.le hj X z - Reading.projected (d.seedEntry hj.le X) =
      d.rowRoot hj.le X z + ∫ t, d.rowTest hj.le z (d.stepDirection hj X z t) := by
  filter_upwards [d.increment hj X,d.direction_integrable hj X] with z hz hi
  have he := d.free_row_difference hj X z
  rw [hz] at he
  rw [(d.rowTest hj.le z).integral_comp_comm hi]
  change _ = _ + rowArm (d.site hj.le) z (d.freeRowRate (level s N θ j) z _)
  rw [← he,rowRoot]
  abel

end Board
end Gauge
end Critical.Shield.Method.Vary
