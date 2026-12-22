import Critical.AnnulusFreeRareMove
import PaperAlignment.PowerLensPrice


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
set_option Elab.async false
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


local instance lensExactVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open FreeSum
local notation "c₁" => 256*(1+|M|)

variable {δ : ℝ}

def exactLens (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 4 ≤ δ*N^θ) : Lens (d.exactView hj hp) := by
  let v := d.exactView hj hp
  have hw : 2*rad j ≤ δ * rad (j+1) := by
    have he := mul_le_mul_of_nonneg_left (d.fit.ratio hj).1 hδ.le
    rw [←mul_div_assoc δ _ (rad j)] at he
    exact (le_div_iff₀ (d.fit.pos hj.le)).mp ((by linarith only [hs] : 2 ≤ δ*(N^θ/2)).trans he)
  have hc : 2*v.old ≤ (δ*v.w)^2 := by
    change 2*(d.site hj.le).S ≤ (δ*rad (j+1))^2
    rw [d.site_time]
    have hj₀ := d.fit.pos hj.le
    nlinarith only [sq_nonneg (rad j),pow_le_pow_left₀ (by positivity) hw 2]
  have hn : (0:ℝ) < ord := by
    letI := d.slice_pos hj
    exact_mod_cast NeZero.pos (ord)
  refine ⟨⟨δ,hδ,hu,hc⟩,?_⟩
  change 1/(ord:ℝ) ≤ δ*v.w
  rw [div_le_iff₀ hn]
  have he := mul_le_mul_of_nonneg_left v.dilation hδ.le
  rw [mul_comm (ord:ℝ),← mul_assoc] at he
  exact (show 1 ≤ δ*(N^θ/2) by linarith only [hs]).trans he

def weightedShort (hδ : 0 < δ) (hj : j < endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  ((FreeSum.Weight.Aperture.factor δ):ℂ)^2 *
    Reading.shortReport (d.site (j:=j+1) hj).positive hδ
      (Reading.carry (d.site (j:=j+1) hj) (d.site hj.le) (d.remainingKernel hj X z)) x

theorem weighted_eq (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 4 ≤ δ*N^θ) (X : TangentV) (x : PT) :
    d.weightedShort hδ hj X x =
      fun z => (d.exactLens hj hp hδ hu hs).touch x (d.remainingKernel hj X z) := by
  funext z
  let v := d.exactView hj hp
  let ℒ := d.exactLens hj hp hδ hu hs
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  have h : 2*b.S ≤ v.w^2 := v.spans
  let H₀ := torusFourierHeat (L:=1) (v.old/16) (by linarith only [v.active])
  exact (Reading.lens_test a b h v.small (d.site_time hj)
    (d.site_pair hj) ℒ.q v.positive (FreeSum.Weight.Aperture.factor δ) (d.remainingKernel hj X z) x).trans
      (congrArg (fun q : ℝ => (q:ℂ)⁻¹ * ⟪H₀ (ℒ.outgoing x.1),
        d.remainingKernel hj X z (H₀ (ℒ.outgoing x.2))⟫_ℂ)
        (show a.S = v.w^2 from d.site_time (j:=j+1) hj))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
