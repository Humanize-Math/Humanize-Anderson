import Critical.SpatialRestartOrbitTerminalDriver
import Critical.AnnulusFreeFitted

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinScreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinScreenSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinScreenBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows

theorem spin_primitive_strong (hi : i < endIndex) (X : Column) (t : UnitTorus)
    (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :
    StronglyMeasurable (b.spinGradient hi X t j) := by
  let S := ((pairs₀) (i+1)).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  exact ((a.realize W S).moved (b.spinTag hi j)).comp_measurable
    (measurable_const.prodMk measurable_id)


theorem spin_screen (hi : i < endIndex) [NeZero ((b.grid.cells ⟨i,hi⟩))] (X : Column) (t : UnitTorus) (hu : 1 ≤ Real.log A) :
    ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ (∀ᵐ z ∂ν₀, z ∈ E) ∧
      ∀ e : Response (ν₀) ((b.grid.cells ⟨i,hi⟩)) (D₁), e.basis = b.spinBasis hi t →
      e.primitive = (fun (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (z : ℕ → Ω) => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z) →
      e.Screened (OffBall.regions W) E t (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ))) := by
  have hn : (0:ℝ) < (b.grid.cells ⟨i,hi⟩) := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log A := zero_lt_one.trans_le hu
  have hσ : 0 < ((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)) := by positivity
  have hw := b.spin_beams_radius hi hu
  have hw₀ : (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)))/16 ≤ (((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)))/4 := by linarith only [hσ]
  let U := {z | ∀ j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)), ∀ l, Supported (b.spinGradient hi X t j z l)
    (closedBall (tile t j) ((((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ)))/4))}
  have hfull : ∀ᵐ z ∂ν₀, z ∈ U :=
    ae_all_iff.mpr fun j => b.spin_support hi X t j (hw.trans hw₀)
  have he : (ν₀) Uᶜ = 0 := ae_iff.mp hfull
  let E := (toMeasurable (ν₀) Uᶜ)ᶜ
  have hm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hh : ∀ᵐ z ∂ν₀, z ∈ E := by
    rw [ae_iff]
    simpa only [E, Set.mem_compl_iff,not_not,Set.setOf_mem_eq,measure_toMeasurable] using he
  refine ⟨E,hm,hh,?_⟩
  intro e hB hT
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  refine ⟨hm,hh,fun V => (OffBall.rawInfo W V).le,by positivity,?_,?_,?_,?_⟩
  · intro j l
    rw [hB]
    filter_upwards [b.spin_beams_basis hi t hu j l] with y hy
    exact fun hmem => hy (fun h' => hmem (closedBall_subset_closedBall hw₀ h'))
  · intro z hz j l
    have hu' : z ∈ U :=
      Classical.byContradiction fun he => hz (subset_toMeasurable _ _ he)
    rw [hT]
    change Supported (c • b.spinGradient hi X t j z l) _
    filter_upwards [hu' j l,Lp.coeFn_smul c (b.spinGradient hi X t j z l)] with y hy hy'
    intro hmem
    rw [hy',Pi.smul_apply,hy hmem,smul_zero]
  · intro j
    rw [hT]
    exact (b.spin_primitive_strong hi X t j).const_smul c
  intro j
  rw [hT]
  exact (b.spin_inside hi X t j (hw.trans (div_le_self hσ.le (by norm_num)))).const_smul c

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
