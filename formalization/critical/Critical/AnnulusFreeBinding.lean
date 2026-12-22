import Critical.AnnulusFreeWhirl
import Critical.AnnulusFrozenSubtract

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlSectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularWhirlSectorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlSectorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem slice_order (hj : j < endIndex) :
    4*L₁ ≤ ord :=
  (d.grids (k:=j+1) hj).cells (Fin.last j)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem slice_pos (hj : j < endIndex) : NeZero (ord) :=
  ⟨(lt_of_lt_of_le (Nat.mul_pos (by decide : (0:ℕ)<4)
    (d.grids (k:=j+1) hj).annulus) (d.slice_order hj)).ne'⟩

def rowTag (hj : j < endIndex) (i : C₁) : Marker N A θ (j+1) :=
  (⟨Fin.last j,i,fun _ => (false,⟨0,(d.grids (k:=j+1) hj).annulus⟩)⟩,false)

def rowValue (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :=
  (d.motion (k:=j+1) hj X).perturb.localY t (d.rowTag hj i)

def rowGradient (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :=
  (d.motion (k:=j+1) hj X).perturb.primitive t (d.rowTag hj i)

def rowBasis (hj : j < endIndex) (t : UnitTorus) (i : C₁) :=
  ((d.pairs (k:=j+1) hj).stencil (endLevel)).h (d.rowTag hj i) t

def rowNoise (hj : j < endIndex) (t : UnitTorus) (i : C₁) :=
  scalarSample W (d.rowBasis hj t i)

def rowDen (hj : j < endIndex) :=
  (s.scheduled d.fit d.small hj.le).denominator h₀

theorem rowTerm (hj : j < endIndex) (X : TangentV)
    (t : UnitTorus) (i : C₁) (u : Step (L₁)) :
    ∀ᵐ z ∂ν₀, (d.motion (k:=j+1) hj X).perturb.term t
      (FreeSum.finalLink (lag) i u) z = (-(((2:ℝ)*L₁)^4)⁻¹ / d.rowDen hj) •
      (d.rowValue hj X t i z • d.rowBasis hj t (i+FreeSum.offset (d.slice_order hj) u) -
        d.rowNoise hj t (i+FreeSum.offset (d.slice_order hj) u) z • d.rowGradient hj X t i z) := by
  let p := FreeSum.finalLink (lag) i u
  let v := d.motion (k:=j+1) hj X
  let r := d.rowTag hj i
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := v.measures.realize W S
  have he : S.h p.2 t = d.rowBasis hj t (i+FreeSum.offset (d.slice_order hj) u) := by
    change Tangent.Cylindrical.Local.test (endLevel) (FreeSum.tile t i + FreeSum.displacement
      (ord) u) (ord:ℝ)⁻¹ =
      Tangent.Cylindrical.Local.test (endLevel)
        (FreeSum.tile t (i + FreeSum.offset (d.slice_order hj) u)) (ord:ℝ)⁻¹
    letI := d.slice_pos hj
    rw [FreeSum.tile_offset]
  have hy : Y.Y p.1 t =ᵐ[ν₀] Y.Y r t :=
    (Y.local_test p.1 t).trans (Y.local_test r t).symm
  have hp : Y.U p.1 t =ᵐ[ν₀] Y.U r t :=
    (Y.identity p.1 t).trans (Y.identity r t).symm
  filter_upwards [hy,hp] with z hz hu
  change (-(((2:ℝ)*L₁)^4)⁻¹ / d.rowDen hj) •
    (Y.Y p.1 t z • S.h p.2 t - scalarSample W (S.h p.2 t) z • Y.U p.1 t z) = _
  rw [hz,hu,he]
  rfl

theorem slice_formula (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
      (∑ p ∈ d.batch (k:=j+1) hj j, (d.motion (k:=j+1) hj X).perturb.term t p z) =
      FreeSum.whirl (d.slice_order hj)
        (d.rowValue hj X t) (d.rowNoise hj t) (d.rowBasis hj t)
        (d.rowGradient hj X t) (d.rowDen hj) z := by
  let v := d.motion (k:=j+1) hj X
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := v.measures.realize W S
  have hv := measured_term W v.measures S
  exact FreeSum.final_sum (μ:=ν₀) (j:=j) (L:=L₁) (E:=D₀) (lag) (d.slice_order hj)
    (d.rowDen hj) (d.rowValue hj X) (d.rowNoise hj) (d.rowBasis hj)
    (d.rowGradient hj X) v.perturb.term
    (fun i u => hv (FreeSum.finalLink (lag) i u))
    (fun i => Y.tested (d.rowTag hj i))
    (fun i => scalarSample_measurable W (S.measured (d.rowTag hj i)))
    (fun i => (S.measured (d.rowTag hj i)).comp_measurable measurable_fst)
    (fun i => Y.moved (d.rowTag hj i)) (d.rowTerm hj X)


def twist (hj : j < endIndex) (X : TangentV) (z : ℕ → Ω) (t : UnitTorus) :=
  FreeSum.whirl (d.slice_order hj)
    (d.rowValue hj X t) (d.rowNoise hj t) (d.rowBasis hj t)
    (d.rowGradient hj X t) (d.rowDen hj) z

theorem whirl_integrable (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, Integrable (d.twist hj X z) volume := by
  filter_upwards [d.slice_formula hj X,d.term_integrable (k:=j+1) hj X] with z he hi
  let v := d.motion (k:=j+1) hj X
  have hx : Integrable (fun t => ∑ p ∈ d.batch (k:=j+1) hj j,
      v.perturb.term t p z) volume :=
    integrable_finset_sum _ (fun p hp => hi p (Finset.mem_filter.mp hp).1)
  exact hx.congr he

theorem whirl_average (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, (d.motion (k:=j+1) hj X).perturb.average volume z -
      (d.motion hj.le X).perturb.average volume z =
      ∫ t, d.twist hj X z t := by
  filter_upwards [d.prefix_average (Nat.le_succ j) hj X,d.slice_formula hj X] with z hz he
  exact hz.trans (integral_congr_ae he)

end Board
end Gauge
end Critical.Shield.Method.Vary
