import PaperAlignment.PowerLensWide
import PaperAlignment.EarlierMotion
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensRestartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Trajectory.FirstContact
variable {Y : Type} [MeasurableSpace Y] {β δ : ℝ} (a : Contact Y β) (hδ : 0 < δ)

def shortPulse (x : UnitTorus) := physicalHeatVector (L:=1) (mul_pos hδ a.positive) x

def shortJump (z : Y) (D : UnitTorusOperator) (x : UnitTorus × UnitTorus) :=
  ((a.S^3 / a.base^2:ℝ):ℂ) * ⟪a.G z (shortPulse a hδ x.1),D (a.G z (shortPulse a hδ x.2))⟫_ℂ

theorem short_report_pulse (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    shortReport a.positive hδ T x =
      ((a.S^3:ℝ):ℂ) * ⟪shortPulse a hδ x.1,T (shortPulse a hδ x.2)⟫_ℂ := rfl

end Critical.Tangent.Reading

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRestartLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

variable {δ : ℝ} (hδ : 0 < δ)

def shortPointOld (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  let a := d.point e
  let b := d.site hi
  let input (x : UnitTorus) := Shot.returned a b z (Reading.shortPulse a hδ x)
  ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
    ⟪input p.1,d.current hi hi X z (input p.2)⟫_ℂ)

def shortPointChange (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  Reading.shortJump (d.point e) hδ z (d.pointForce y hi X z - d.force hi hi X z) p

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem short_point_core (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω)
    (hp : a.b.ref.D = b.b.ref.D) (v : State) (V U P T : Op) (p : PT)
    (hP : P = Shot.sandwich a z v V) (hT : T = Shot.sandwich b z v U) :
    Reading.shortReport a.positive hδ P p =
      ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
        ⟪Shot.returned a b z (Reading.shortPulse a hδ p.1),
          T (Shot.returned a b z (Reading.shortPulse a hδ p.2))⟫_ℂ) -
        Reading.shortJump a hδ z (V-U) p := by
  rw [hP,hT,Reading.short_report_pulse,Reading.shortJump,←mul_sub,
    ← Shot.restart a b z hp v V U,←mul_assoc,
    ←Complex.ofReal_mul,div_mul_cancel₀ _ (sq_pos_of_pos a.base_pos).ne']


theorem short_point_report (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    Reading.shortReport (d.point e).positive hδ (d.pointRow e hi X z) p =
      d.shortPointOld e hδ hi X z p - d.shortPointChange e hδ hi X z p := by
  have hp := (d.point e).principal.trans (d.site hi).principal.symm
  exact short_point_core hδ (d.point e) (d.site hi) z hp _ _ _ _ _ p
    (d.point_eq e hi X z) (d.current_eq hi hi X z)

theorem short_entry_restart (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ (i k : ℕ) (hi : i ≤ k) (hk : k ≤ endIndex) (x : PT),
      d.shortRowEntry hδ hk X e.bound e.arc x z =
        d.shortPointOld e hδ (hi.trans hk) X z x -
        d.shortPointChange e hδ (hi.trans hk) X z x +
          ∑ l ∈ Finset.Ico i k, Reading.shortReport (d.point e).positive hδ (d.pointMotion e l X z) x := by
  filter_upwards [d.point_motion e X] with z hz i k hi hk x
  have hw : d.shortRowEntry hδ hk X e.bound e.arc x z =
      Reading.shortReport (d.point e).positive hδ (d.pointRow e hk X z) x := by
    rw [shortRowEntry,d.runningRow_block hk X e z]
    rfl
  rw [hw,hz i k hi hk,←d.short_point_report e hδ (hi.trans hk) X z x]
  simp only [Reading.shortReport,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,inner_add_right,inner_sum,mul_add,Finset.mul_sum]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
