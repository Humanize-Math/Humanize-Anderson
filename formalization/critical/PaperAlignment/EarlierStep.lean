import PaperAlignment.PowerFootprint
import Critical.AnnulusFreeTwinTrack
import Critical.AnnulusFreeMaterialLp
import Critical.AnnulusFreeJointField

/-! Projecting the physical board motion into a ball with fixed center. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance iEarlierStepMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierStepBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))



local notation "Q₀" => allowance N θ



theorem earlier_step_ball (hj : j < endIndex) [NeZero (ord)]
    (t x : UnitTorus) (h : d.Genuine hj X H t) (hl : 1 ≤ Real.log N)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hcol : colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hg : 0 < g) (hr : 0 ≤ ((load₀).D j X + reserve N H/2))
    (hd : g/4 ≤ |d.rowDen hj|) {r : ℝ} (ht : r ≤ (σ₁)/4) :
    Even.Bound (ν₀) 128 (fun z => beams (endLevel+1) x r (d.stepDirection hj X z t))
      ((Q₀)^6*((N^θ)⁻¹*(((load₀).D j X + reserve N H/2))/g)) := by
  let I := footprint (ord) (σ₁) x t
  have hnn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hW : (σ₁) ≤ (FreeSum.depth N (c₁):ℝ)/(ord:ℝ) :=
    (show (σ₁) ≤ 2*(σ₁) by linarith only [show 0 < (σ₁) from hc.width]).trans hc.distance
  have hI : (I.card:ℝ) ≤ Q₀ := (footprint_card hW).trans hcol
  have hc' := d.beams_budget hj t hl h hc hg hr hd I hI
  have he (k : C₁) : ‖d.rowBasis hj t k‖ ≤ 1 :=
    (test_one (endLevel) (FreeSum.tile t k) (inv_pos.mpr hnn)).le
  refine ⟨hc'.nn,?_,?_⟩
  · exact ((beams (endLevel+1) x r).continuous.comp_stronglyMeasurable
      (d.step_measured hj X t)).aestronglyMeasurable
  simp only [Nat.cast_ofNat]
  refine (eLpNorm_mono_ae ?_).trans hc'.bound
  filter_upwards [d.beams_primitive hj X t hl] with z hp
  have he' : d.stepDirection hj X z t = whirl (d.slice_order hj)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z) (d.rowNoise hj t) (d.rowBasis hj t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z) (d.rowDen hj) z :=
    (whirl_scale _ _ _ _ _ _ _ z).symm
  rw [he',Real.norm_eq_abs]
  exact (whirl_footprint (d.slice_order hj)
    (fun i z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z)
    (d.rowNoise hj t) (d.rowBasis hj t)
    (fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z)
    (d.rowDen hj) z x hc.width.le ht he (d.beams_basis hj t hl) hp).trans (le_abs_self _)

theorem earlier_step_average (hj : j < endIndex) [NeZero (ord)]
    (x : UnitTorus) (h : ∀ t, d.Genuine hj X H t) (hl : 1 ≤ Real.log N)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hcol : colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hg : 0 < g) (hr : 0 ≤ ((load₀).D j X + reserve N H/2))
    (hd : g/4 ≤ |d.rowDen hj|) {r : ℝ} (ht : r ≤ (σ₁)/4) :
    Even.Bound (ν₀) 128 (fun z => beams (endLevel+1) x r (∫ t, d.stepDirection hj X z t))
      ((Q₀)^6*((N^θ)⁻¹*(((load₀).D j X + reserve N H/2))/g)) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have hp := fun t => d.earlier_step_ball hj t x (h t) hl hc hcol hg hr hd ht
  exact projected_average (by decide) (hp x).pos (fun t z => d.stepDirection hj X z t)
    (beams (endLevel+1) x r) (d.direction_meas hj X) (d.direction_integrable hj X) hp

end Board
end Gauge
end Critical.Shield.Method.Vary