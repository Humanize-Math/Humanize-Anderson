import Critical.SpatialRestartOrbitTerminalMeasured
import Critical.AnnulusFreeStepper











noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalTwistInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitTerminalTwistSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitTerminalTwistBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def spinTag (hi : i < endIndex) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) : Ix :=
  (⟨⟨i,hi⟩,j,fun _ => (false,⟨0,b.ready.annulus⟩)⟩,false)

def spinEdge (hi : i < endIndex) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (u : FreeSum.Step (L₁)) : Ix × Ix :=
  let v : Edge b.grid.cells (annulus A θ) := ⟨⟨i,hi⟩,j,u⟩
  ((v,false),(v,true))

def spinValue (hi : i < endIndex) (X : Column) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :=
  (b.terminalMotion (i+1) X).perturb.localY t (b.spinTag hi j)

def spinGradient (hi : i < endIndex) (X : Column) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :=
  (b.terminalMotion (i+1) X).perturb.primitive t (b.spinTag hi j)

def spinBasis (hi : i < endIndex) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :=
  (((pairs₀) (i+1)).stencil (last)).h (b.spinTag hi j) t

def spinNoise (hi : i < endIndex) (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :=
  scalarSample W (b.spinBasis hi t j)

def spinDen (i : ℕ) := (s.flat_shot b.grid i).denominator h

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_sum {E : Type} [AddCommMonoid E] (hi : i < endIndex) (V : Ix × Ix → E) :
    ∑ p ∈ b.batch (i+1) i, V p =
      ∑ j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩), ∑ u, V (b.spinEdge hi j u) := by
  let G (q : FreeSum.Cell (b.grid.cells ⟨i,hi⟩) × FreeSum.Step (L₁)) := b.spinEdge hi q.1 q.2
  have hG : Function.Injective G := by
    intro u v e
    have hu : (Sigma.mk ⟨i,hi⟩ u : Edge b.grid.cells (annulus A θ)) = (Sigma.mk ⟨i,hi⟩ v : Edge b.grid.cells (annulus A θ)) :=
      congrArg (fun p => p.1.1) e
    exact (Sigma.mk.inj hu).2 |> eq_of_heq
  rw [←Fintype.sum_prod_type' (fun j u => V (b.spinEdge hi j u))]
  change _ = ∑ q, V (G q)
  rw [←Finset.sum_image (f:=V) hG.injOn]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨k,u⟩,_,rfl⟩ := Finset.mem_image.mp hp
    change i ≤ k.val at hq
    change k.val < i+1 at hr
    have he : k = ⟨i,hi⟩ := Fin.ext (by change k.val = i; omega)
    subst k
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  · intro hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨⟨i,hi⟩,u⟩,Finset.mem_univ _,rfl⟩,Nat.lt_succ_self _⟩,le_rfl⟩

theorem spin_term (hi : i < endIndex) (X : Column)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (u : FreeSum.Step (L₁)) :
    ∀ᵐ z ∂ν₀, (b.terminalMotion (i+1) X).perturb.term t
      (b.spinEdge hi j u) z = (-(((2:ℝ)*L₁)^4)⁻¹ / b.spinDen i) •
      (b.spinValue hi X t j z • b.spinBasis hi t (j+FreeSum.offset (b.ready.cells ⟨i,hi⟩) u) -
        b.spinNoise hi t (j+FreeSum.offset (b.ready.cells ⟨i,hi⟩) u) z • b.spinGradient hi X t j z) := by
  let p := b.spinEdge hi j u
  let v := b.terminalMotion (i+1) X
  let r := b.spinTag hi j
  let S := ((pairs₀) (i+1)).stencil (last)
  let Y := v.measures.realize W S
  have he : S.h p.2 t = b.spinBasis hi t (j+FreeSum.offset (b.ready.cells ⟨i,hi⟩) u) := by
    change Tangent.Cylindrical.Local.test (last) (FreeSum.tile t j + FreeSum.displacement
      (b.grid.cells ⟨i,hi⟩) u) (b.grid.cells ⟨i,hi⟩:ℝ)⁻¹ =
      Tangent.Cylindrical.Local.test (last)
        (FreeSum.tile t (j + FreeSum.offset (b.ready.cells ⟨i,hi⟩) u)) (b.grid.cells ⟨i,hi⟩:ℝ)⁻¹
    letI := b.turn_pos hi
    rw [FreeSum.tile_offset]
  have hy : Y.Y p.1 t =ᵐ[ν₀] Y.Y r t :=
    (Y.local_test p.1 t).trans (Y.local_test r t).symm
  have hp : Y.U p.1 t =ᵐ[ν₀] Y.U r t :=
    (Y.identity p.1 t).trans (Y.identity r t).symm
  filter_upwards [hy,hp] with z hz hu
  change (-(((2:ℝ)*L₁)^4)⁻¹ / b.spinDen i) •
    (Y.Y p.1 t z • S.h p.2 t - scalarSample W (S.h p.2 t) z • Y.U p.1 t z) = _
  rw [hz,hu,he]
  rfl

theorem spin_whirl (hi : i < endIndex) (X : Column) (t : UnitTorus) :
    (fun z => ∑ e ∈ b.batch (i+1) i, (b.terminalMotion (i+1) X).perturb.term t e z) =ᵐ[ν₀]
      FreeSum.whirl (b.ready.cells ⟨i,hi⟩) (b.spinValue hi X t) (b.spinNoise hi t)
        (b.spinBasis hi t) (b.spinGradient hi X t) (b.spinDen i) := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (b.spin_term hi X t j))] with z hz
  rw [b.spin_sum hi,FreeSum.whirl_sum]
  have hs : FreeSum.size (L₁) ^ 2 = ((2:ℝ)*L₁)^4 := by unfold FreeSum.size; ring
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => hz j u

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
