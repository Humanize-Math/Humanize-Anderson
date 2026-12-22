import Critical.TangentDuoSpinRing
import Critical.TangentDuoSpinColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinCubeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinCubeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinCubeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_round (hi : i < endIndex) :
    let a := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
    a ≤ r₁ ∧ r₁ ≤ a*(1+(r₁)) := by
  intro a
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  refine ⟨(div_le_iff₀' hn).mpr (b.turn_spacing hi).1,?_⟩
  have hu : (b.grid.cells ⟨i,hi⟩:ℝ) ≤ Real.exp (-b.grid.atTime i)+1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  unfold a
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' hn]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq ?_
  rw [FlatGrid.scale,add_mul,one_mul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne']

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_cube_formula (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (t : UnitTorus) (T : Op) (ℓ : ℝ)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :
    let v := b.turnView hi hl hu
    let a := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
    v.cellMean ℓ t T j = ((r₁)/a)^2 * ((r₁)^8)⁻¹ *
      (∫ u in Shot.cube a ℓ (tile t j), ((q₁).cubeEntry h T u).re) := by
  intro v a
  let F (u : Atom) := (v.kernel T u).re
  let x := tile t j
  have hp : (b.front i).S = (r₁)^2 := by
    rw [b.front_time,two_mul,Real.exp_add]
    exact (sq _).symm
  have he (u : Atom) : ((q₁).cubeEntry h T u).re = ((r₁)^6) * F u := by
    change ((((b.front i).S^3:ℝ):ℂ) * v.kernel T u).re = _
    rw [Complex.re_ofReal_mul,hp,← pow_mul]
  change (∫ u in FreeSum.patch a ℓ 0, (a^2)⁻¹ * F (u + (x,x)) ∂Measure.prod volume volume) = _
  rw [integral_const_mul,← moved_cell ℓ F x a]
  simp_rw [he]
  rw [integral_const_mul]
  change (a^2)⁻¹ * FreeSum.tiles a ℓ F x = _ * (_ * FreeSum.tiles a ℓ F x)
  have hr : 0 < r₁ := Real.exp_pos _
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have ha : 0 < a := one_div_pos.mpr hn
  field_simp
  ring

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
