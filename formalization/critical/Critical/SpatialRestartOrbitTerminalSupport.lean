import Critical.SpatialRestartOrbitTerminalTwist
import Critical.AnnulusFreeAtlas
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalSupportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitTerminalSupportSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitTerminalSupportBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
theorem spin_support (hi : i < endIndex) (X : Column) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩))
    {r : ℝ} (hw : 16*(D₀*Real.log A)/(b.grid.cells ⟨i,hi⟩:ℝ) ≤ r) :
    ∀ᵐ z ∂ν₀, ∀ l, Supported (b.spinGradient hi X t j z l)
      (closedBall (FreeSum.tile t j) r) := by
  let S := ((pairs₀) (i+1)).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  filter_upwards [a.primitive_projection W S (b.spinTag hi j) t] with z hz
  change b.spinGradient hi X t j z ∈ Set.range (S.region (b.spinTag hi j) t) at hz
  obtain ⟨u,hu⟩ := hz
  rw [← hu]
  intro l
  let P' := (pairs₀) (i+1)
  let p := b.spinTag hi j
  have hh := (tube (last) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (last) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem spin_inside (hi : i < endIndex) (X : Column) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩))
    {r : ℝ} (hw : 16*(D₀*Real.log A)/(b.grid.cells ⟨i,hi⟩:ℝ) ≤ r) :
    StronglyMeasurable[(OffBall.regions W).completed.info (closedBall (FreeSum.tile t j) r)]
      (b.spinGradient hi X t j) := by
  let S := ((pairs₀) (i+1)).stencil (last)
  let a := (b.terminalMotion (i+1) X).measures
  apply a.primitive_inside W S (b.spinTag hi j) t
  intro u l
  let P' := (pairs₀) (i+1)
  let p := b.spinTag hi j
  have hh := (tube (last) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (last) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_beams_basis (hi : i < endIndex)
    (t : UnitTorus) (hl : 1 ≤ Real.log A) (k : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :
    ∀ a, Supported (b.spinBasis hi t k a) (closedBall (tile t k) (((c₁*Real.log A/(b.grid.cells ⟨i,hi⟩:ℝ)))/16)) := by
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hx : 0 < Real.log A := zero_lt_one.trans_le hl
  have hi' : (b.grid.cells ⟨i,hi⟩:ℝ)⁻¹/2 ≤ ((c₁*Real.log A/(b.grid.cells ⟨i,hi⟩:ℝ)))/16 := by
    rw [←one_div,div_right_comm,div_right_comm (c₁*Real.log A)]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_nonneg (abs_nonneg D₀) hx.le]
  intro l
  change Supported (Tangent.Cylindrical.Local.test (last) (tile t k) (b.grid.cells ⟨i,hi⟩:ℝ)⁻¹ l) _
  rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
  split
  · exact cell_support _ _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hi'))
  filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from
    Lp.coeFn_zero ℝ 2 _] with z hz
  exact fun _ => hz

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_beams_radius (hi : i < endIndex) (hl : 1 ≤ Real.log A) :
    16*(D₀*Real.log A)/(b.grid.cells ⟨i,hi⟩:ℝ) ≤ ((c₁*Real.log A/(b.grid.cells ⟨i,hi⟩:ℝ)))/16 := by
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hx : 0 < Real.log A := zero_lt_one.trans_le hl
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ hn.le
  linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self D₀) hx.le]

theorem spin_beams_primitive (hi : i < endIndex)
    (X : Column) (t : UnitTorus) (hl : 1 ≤ Real.log A) :
    ∀ᵐ z ∂ν₀, ∀ k a, Supported (((Shot.factor A (r₀) w.2.1.2.1 X) • b.spinGradient hi X t k z) a)
      (closedBall (tile t k) (((c₁*Real.log A/(b.grid.cells ⟨i,hi⟩:ℝ)))/16)) := by
  have hw := b.spin_beams_radius hi hl
  apply ae_all_iff.2
  intro k
  filter_upwards [b.spin_support hi X t k hw] with z hz
  intro l
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  change Supported (c • b.spinGradient hi X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul c (b.spinGradient hi X t k z l)] with y hy hy'
  intro h'
  rw [hy',Pi.smul_apply,hy h',smul_zero]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
