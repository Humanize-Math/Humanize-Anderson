import Critical.AnnulusFreeRepresentative
import Critical.AnnulusFreeCurrent
import Critical.AnnulusFreeJointRate
import Critical.AnnulusStrongGood
import Critical.AnnulusPointMeas

/-! Measurability of the full annular integrand on the restricted law.
We use only measurability on each deterministic noise direction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularWhirlJointSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlJointBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
local notation "π₀" => coord (endLevel+1)

local instance annularWhirlJointVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem direction_meas (hj : j < endIndex) (X : TangentV) :
    StronglyMeasurable (fun u : UnitTorus × (ℕ → Ω) => d.stepDirection hj X u.2 u.1) := by
  let v := d.motion (k:=j+1) hj X
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := v.measures.realize W S
  exact (FreeSum.whirl_measured (d.slice_order hj) (d.rowDen hj)
    (d.rowValue hj X) (d.rowNoise hj) (d.rowBasis hj) (d.rowGradient hj X)
    (fun i => Y.tested (d.rowTag hj i))
    (fun i => scalarSample_measurable W (S.measured (d.rowTag hj i)))
    (fun i => (S.measured (d.rowTag hj i)).comp_measurable measurable_fst)
    (fun i => Y.moved (d.rowTag hj i))).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowTest_meas (hj : j < endIndex) (hr : Regime C N θ) (u : D₀) :
    AEStronglyMeasurable (fun z => d.rowTest hj.le z u) (d.pointLaw (j+1)) := by
  let a := d.site hj.le
  have hb : StronglyMeasurable a.b.V := by
    have hh := s.potential_meas (level s N θ j) w
    rw [funext ((h₀).potential (level s N θ j))] at hh
    exact hh
  have hg := (Shot.green_meas a hb).aestronglyMeasurable (μ:=d.pointLaw j)
  have hu := (h₀).derivative_meas (π₀) (s.scheduled d.fit d.small hj.le).bound
    (U:=fun _ => u) aestronglyMeasurable_const
  refine AEStronglyMeasurable.mono_measure ?_
    (Measure.restrict_mono (Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr)) le_rfl)
  exact (hg.mul (hu.mul hg)).const_smul (((a.base^2)⁻¹:ℝ):ℂ)

theorem rowRoot_meas (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) :
    AEStronglyMeasurable (d.rowRoot hj.le X) (d.pointLaw (j+1)) := by
  refine AEStronglyMeasurable.mono_measure ?_
    (Measure.restrict_mono (Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr)) le_rfl)
  exact (d.current_mem hj.le hj.le X).1.sub aestronglyMeasurable_const

def rowSample (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (z : ℕ → Ω) :=
  d.readRoot hj.le X z + d.rowTest hj.le z (d.stepDirection hj X z t)

theorem rowSample_meas (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) :
    AEStronglyMeasurable (Function.uncurry (d.rowSample hj X))
      ((volume : Measure UnitTorus).prod (d.pointLaw (j+1))) := by
  letI : IsFiniteMeasure (d.pointLaw (j+1)) := by unfold pointLaw; infer_instance
  exact ((d.readRoot_strong hj.le X).aestronglyMeasurable.comp_quasiMeasurePreserving
    (f:=@Prod.snd UnitTorus (ℕ → Ω)) Measure.quasiMeasurePreserving_snd).add
      (FreeSum.random_rate_prod (T:=d.rowTest hj.le) (d.rowTest_meas hj hr)
        (d.direction_meas hj X))

end Board
end Gauge
end Critical.Shield.Method.Vary
