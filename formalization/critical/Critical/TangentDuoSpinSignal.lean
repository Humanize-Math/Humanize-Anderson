import Critical.TangentDuoSpinFields
import Critical.AnnulusFreeProbeLaw
import Critical.AnnulusEvenScan
import Critical.TangentDuoPlateBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinSignalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinSignalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinSignalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

theorem spin_window (hi : i < endIndex) (X : Column) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {r : ℝ} (hw : 16*(D₀*Real.log A)/((b.grid.cells ⟨i,hi⟩):ℝ) ≤ r) :
    Measurable[(OffBall.regions W).completed.info (closedBall (FreeSum.tile t k) r)]
      (b.spinValue hi X t k) := by
  let S := (((pairs₀) (i+1))).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  apply a.inside W S (b.spinTag hi k) t
  intro u l
  let P' := ((pairs₀) (i+1))
  let p := b.spinTag hi k
  have hh := (tube (last) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (last) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem spin_extreme (hi : i < endIndex) (X : Column) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {π : ℝ} (hb : Even.Bound ν₀ 128 ((b.terminalWalk X (i+1) i).read (FreeSum.tile t k)) (π/Shot.factor A (r₀) w.2.1.2.1 X)) :
    FreeSum.Bill ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t k z) (π+π) := by
  let S := (((pairs₀) (i+1))).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  let v := FlatTape.sampleRows b.grid (b.terminalWalk X (i+1))
  have he := v.conditional_even W (h.channels (last)) S (b.spinTag hi k) t
    (by decide : (128:ℕ) ≠ 0) hb
  have hm : Measurable (b.spinValue hi X t k) :=
    ((a.realize W S).tested (b.spinTag hi k)).comp (measurable_const.prodMk measurable_id)
  have hh : FreeSum.Bill ν₀ (b.spinValue hi X t k) (π/Shot.factor A (r₀) w.2.1.2.1 X + π/Shot.factor A (r₀) w.2.1.2.1 X) :=
    ⟨he.pos,hm,by simpa only [Nat.cast_ofNat] using he.upper⟩
  have hc : 0 < Shot.factor A (r₀) w.2.1.2.1 X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine (hh.scale (Shot.factor A (r₀) w.2.1.2.1 X)).mono ?_
  rw [abs_of_pos hc,← add_div,mul_div_cancel₀ _ hc.ne']

theorem spin_primitive (hi : i < endIndex) (X : Column) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {π : ℝ} (hy : FreeSum.Bill ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t k z) π) :
    FreeSum.Bill ν₀ (fun z => ‖Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t k z‖) (Turn.stop*π) := by
  let S := (((pairs₀) (i+1))).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  let u : FreeSum.Step (L₁) := fun _ => (false,⟨0,b.ready.annulus⟩)
  let p := b.spinEdge hi k u
  have hp : p ∈ S.active := by
    change p ∈ ((pairs₀) (i+1)).active
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨⟨i,hi⟩,k,u⟩,Finset.mem_univ _,rfl⟩,Nat.lt_succ_self _⟩
  exact a.primitive_bound W S p hp t (c:=Shot.factor A (r₀) w.2.1.2.1 X) (B:=π) hy

theorem spin_zero (hi : i < endIndex) (X : Column) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :
    (∫ z, Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t k z ∂ν₀) = 0 := by
  let S := (((pairs₀) (i+1))).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  rw [integral_const_mul,show (∫ z, b.spinValue hi X t k z ∂ν₀) = 0 from
    a.centered W S (b.spinTag hi k) t, mul_zero]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
