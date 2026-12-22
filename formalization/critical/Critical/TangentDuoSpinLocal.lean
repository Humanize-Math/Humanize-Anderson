import Critical.TangentDuoSpinFields
import Critical.AnnulusFreeProbeLaw
import Critical.AnnulusFreeCondition
import Critical.TangentDuoPlateBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


def spinLocal (hi : i < endIndex) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :=
  let S := (((pairs₀) (i+1))).stencil (last)
  MeasurableSpace.comap (Raw.localField W (h.channels (last))
    (S.region (b.spinTag hi k) t)) inferInstance

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_local_le (hi : i < endIndex) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :
    b.spinLocal hi t k ≤ (inferInstance : MeasurableSpace (ℕ → Ω)) :=
  (Raw.local_test W (h.channels (last))
    (((((pairs₀) (i+1))).stencil (last)).region (b.spinTag hi k) t)).measured.comap_le

theorem spin_conditional (hi : i < endIndex) (X : Column) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :
    let G := (b.terminalWalk X (i+1) i).read (FreeSum.tile t k)
    b.spinValue hi X t k =ᵐ[ν₀] fun z => ((ν₀)[G|b.spinLocal hi t k]) z - ∫ b, G b ∂ν₀ := by
  intro G
  let S := (((pairs₀) (i+1))).stencil (last)
  let a := FlatTape.sampleRows b.grid (b.terminalWalk X (i+1))
  exact a.read_conditional W (h.channels (last)) S (b.spinTag hi k) t

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_local_inside (hi : i < endIndex) (t : UnitTorus) (k : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {r : ℝ} (hw : 16*(D₀*Real.log A)/((b.grid.cells ⟨i,hi⟩):ℝ) ≤ r) :
    b.spinLocal hi t k ≤ (OffBall.regions W).completed.info (closedBall (FreeSum.tile t k) r) := by
  let S := (((pairs₀) (i+1))).stencil (last)
  suffices hh : ∀ u l, Supported (S.region (b.spinTag hi k) t u l) (closedBall (FreeSum.tile t k) r) by
    obtain ⟨V,hV,he⟩ := Raw.projected_tape W (h.channels (last)) _ hh
    exact ((OffBall.regions W).version hV he.symm).comap_le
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

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
