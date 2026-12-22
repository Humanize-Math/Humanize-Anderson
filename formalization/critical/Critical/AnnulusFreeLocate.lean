import Critical.AnnulusFreeRegistered

/-! The carried kernel is divided by the exact cell volume at the measured scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance whirlReadScaleedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance whirlReadScaleVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open FreeSum

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cube_location (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (ℓ : ℝ) (x : UnitTorus) (T : UnitTorusOperator) (i : C₁) :
    (d.exactView hj hp).cellMean ℓ x T i =
      (s.scheduled d.fit d.small hj.le).cubeIntegral (h₀) (rad j) ℓ T (tile x i) := by
  let v := d.exactView hj hp
  let p := s.scheduled d.fit d.small hj.le
  let r := rad j
  have hr : 0 < r := d.fit.pos hj.le
  have ho : 1/(ord:ℝ) = r := (one_div _).trans (inv_order hj)
  have he (u : PT) : (p.cubeEntry (h₀) T u).re = (r^2)^3 * (v.kernel T u).re := by
    change ((((d.site hj.le).S^3:ℝ):ℂ) * v.kernel T u).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,d.site_time]
  let F (u : PT) := (v.kernel T u).re
  have hv : v.cellMean ℓ x T i = (r^2)⁻¹ * tiles r ℓ F (tile x i) := by
    rw [moved_cell, View.cellMean, ←integral_const_mul]
    simp only [View.localValue,ho]
    rfl
  change v.cellMean ℓ x T i = p.cubeIntegral (h₀) r ℓ T (tile x i)
  rw [hv,Shot.cubeIntegral]
  simp_rw [he]
  rw [integral_const_mul,←mul_assoc]
  have h : (r^8)⁻¹ * (r^2)^3 = (r^2)⁻¹ := by field_simp; ring
  rw [h]; rfl

theorem locations (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (X : TangentV) (x : UnitTorus) (i : C₁) (z : ℕ → Ω) :
    (d.exactView hj hp).cellMean (M*Real.log N) x
      (d.current hj.le hj.le X z - ∫ b, d.current hj.le hj.le X b ∂ν₀) i =
        d.reading hj X (tile x i) z := by
  rw [d.cube_location hj hp]
  rfl

theorem located_walk (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (X : TangentV) (x : UnitTorus) (i : C₁) :
    ∀ᵐ z ∂ν₀, (d.walk X (j+1) j).read (tile x i) z =
      d.good.indicator (fun t => Shot.trim A
        ((d.exactView hj hp).cellMean (M*Real.log N) x
          (d.current hj.le hj.le X t - ∫ b, d.current hj.le hj.le X b ∂ν₀) i /
            Shot.factor A (r₀) w.2.1.2.1 X)) z := by
  simp_rw [d.locations hj hp X x i]
  exact (d.row_formula (k:=j+1) hj X (Nat.lt_succ_self j)).mono fun _ hz => hz (tile x i)

end Board
end Gauge
end Critical.Shield.Method.Vary
