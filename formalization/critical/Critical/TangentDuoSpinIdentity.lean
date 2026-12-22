import Critical.SpatialRestartOrbitTerminalDriver
import Critical.AnnulusFreeAngles
import Critical.AnnulusFreeFlat
import Critical.AnnulusFreeAverages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinIdentityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinIdentitySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinIdentityBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] Room.dual

def spinPotential (i : ℕ) (z : ℕ → Ω) :=
  -(s.flat_shot b.grid i).observedMode 0 w z

def spinFunctional (i : ℕ) (z : ℕ → Ω) : D₁ →L[ℝ] ℝ :=
  -((s.flat_shot b.grid i).modeFunctional h 0 z).comp
    (h.jointRate (π₁) ((level) i) z)

theorem spin_identity (hi : i < endIndex) (X : Column) (ha : 1 ≤ A) :
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩),
    Integrable (fun z => b.spinFunctional i z (b.spinGradient hi X t j z)) ν₀ ∧
    Integrable (fun z => b.spinValue hi X t j z * b.spinPotential i z) ν₀ ∧
    (∫ z, b.spinFunctional i z (b.spinGradient hi X t j z) ∂ν₀) =
      ∫ z, b.spinValue hi X t j z * b.spinPotential i z ∂ν₀ := by
  let p := s.flat_shot b.grid i
  let a := b.terminalMotion (i+1) X
  obtain ⟨e⟩ := a.swirls ha
  have he : (level) i ≤ last := by
    have hc := b.terminal_levels hi.le
    change (level) i ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hc
    rwa [b.grid.last] at hc
  have hr := e.at_mode p he
  filter_upwards [hr] with t ht
  intro j
  let u : FreeSum.Step (L₁) := fun _ => (false,⟨0,b.ready.annulus⟩)
  let k := b.spinEdge hi j u
  have hk : k ∈ a.perturb.active t := by
    change k ∈ ((pairs₀) (i+1)).active
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨⟨i,hi⟩,j,u⟩,Finset.mem_univ _,rfl⟩,Nat.lt_succ_self _⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht k hk
  unfold spinFunctional spinPotential
  simp only [ContinuousLinearMap.neg_apply,mul_neg,integral_neg]
  exact ⟨h₁.neg,h₂.neg,congrArg Neg.neg h₃⟩

theorem spin_identities (hi : i < endIndex) (X : Column) (ha : 1 ≤ A)
    [NeZero (b.grid.cells ⟨i,hi⟩)] :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ e : Response (ν₀) (b.grid.cells ⟨i,hi⟩) (D₁),
        e.Y = (fun j z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z) →
        e.primitive = (fun j z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hi X t j z) →
        e.Identities (b.spinPotential i) (b.spinFunctional i) := by
  filter_upwards [b.spin_identity hi X ha] with t ht
  intro e hY hP
  constructor
  · intro j
    simp only [hP,map_smul,smul_eq_mul]
    exact (ht j).1.const_mul _
  · intro j
    simp only [hY,mul_assoc]
    exact (ht j).2.1.const_mul _
  intro j
  simp only [hY,hP,map_smul,smul_eq_mul,mul_assoc,integral_const_mul,(ht j).2.2]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_constant (hi : i < endIndex) [NeZero (b.grid.cells ⟨i,hi⟩)]
    (t : UnitTorus) (e : Response (ν₀) (b.grid.cells ⟨i,hi⟩) (D₁)) (hb : e.basis = b.spinBasis hi t) :
    e.constantMode = oneSlot (0:Fin ((last)+1)) (probeCell univ MeasurableSet.univ) := by
  rw [Response.constantMode,hb]
  exact basis_total (n:=b.grid.cells ⟨i,hi⟩) (last) t

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
