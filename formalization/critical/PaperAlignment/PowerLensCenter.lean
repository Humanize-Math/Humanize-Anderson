import PaperAlignment.PowerLensRate
import PaperAlignment.PowerCrudeFreeFull
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

open scoped ENNReal
open FreeSum
local notation "load₀" => d.physicalReadings
variable {g : ℝ}


def shortCost (δ : ℝ) := (FreeSum.Weight.Aperture.factor δ ^ 2)⁻¹

variable {δ : ℝ} (hδ : 0 < δ)

def shortSample (hj : j < endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  Reading.shortReport (d.site (j:=j+1) hj).positive hδ
    (Reading.carry (d.site (j:=j+1) hj) (d.site hj.le) (d.current hj.le hj X z)) x

def shortCentered (hj : j < endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  d.shortSample hδ hj X x z - ∫ b, d.shortSample hδ hj X x b ∂ν₀

theorem short_center_bound (hj : j < endIndex) (X : TangentV) (x : PT)
    (hh : Bound ν₀ 128 (d.weightedShort hδ hj X x) H) :
    Bound ν₀ 128 (d.shortCentered hδ hj X x) (shortCost δ*(H+H)) := by
  let a := d.site (j:=j+1) hj
  let b := d.site hj.le
  let P₀ := Reading.projected (d.seedEntry hj.le X)
  let c := Reading.shortReport a.positive hδ (Reading.carry a b P₀) x
  let F := fun z => shortCost δ • d.weightedShort hδ hj X x z
  have hp := FreeSum.Weight.Aperture.factor_pos a.a hδ
  have hu : 0 < shortCost δ := by unfold shortCost; positivity
  have hf : Bound ν₀ 128 F (shortCost δ*H) := by
    have hc := hh.scale (shortCost δ)
    rw [Real.norm_eq_abs,abs_of_pos hu] at hc
    exact hc
  have he : d.shortSample hδ hj X x = fun z => F z + c := by
    funext z
    let T := d.current hj.le hj X z
    change Reading.shortReport a.positive hδ (Reading.carry a b T) x =
      shortCost δ • (((FreeSum.Weight.Aperture.factor δ):ℂ)^2 *
        Reading.shortReport a.positive hδ (Reading.carry a b (T - P₀)) x) +
        Reading.shortReport a.positive hδ (Reading.carry a b P₀) x
    have hn : (↑(FreeSum.Weight.Aperture.factor δ):ℂ)^2 ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')
    rw [shortCost,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,
      inv_mul_cancel_left₀ hn,Reading.carry_sub]
    simp only [Reading.shortReport,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right,mul_sub,sub_add_cancel]
  have hc : d.shortCentered hδ hj X x = fun z => F z - ∫ b, F b ∂ν₀ := by
    funext z
    rw [shortCentered,he,integral_add (hf.integral (by decide)) (integrable_const c)]
    simp [F]
  rw [hc,mul_add]
  exact hf.sub (Bound.constant (hf.mean (by decide))) (by decide)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
