import Critical.TangentDuoSpinWhole
import Critical.TangentDuoSpinPaired

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinStableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinStableSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinStableBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i



local notation "ε₀" => Real.exp (-256*((historyExponent m+63)*A))
local notation "ε₁" => Real.exp (-256*((historyExponent m+62)*A))

def SpinPair (hi : i < endIndex) (v : View (b.grid.cells ⟨i,hi⟩) A θ)
    (t : UnitTorus) (g : ℝ) (S : Set (ℕ → Ω)) : Prop :=
  let n := b.grid.cells ⟨i,hi⟩
  let L := (c₁)*Real.log A/(n:ℝ)
  ∀ j : FreeSum.Cell n,
    ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t j) (L/4))).le,
      z.1 ∉ S → z.2 ∉ S → ∀ u,
        let a := beams ((last)+1) (tile t j) (L/4) u
        ∀ p ∈ FreeSum.patch (1/(n:ℝ)) (D₀*Real.log A) 0,
        |(v.kernel (b.turnTest i z.1 a - b.turnTest i z.2 a) (View.baseAt t j p)).re| ≤
          (g*‖a‖)/A^11/(1/(n:ℝ))^6

def SpinIndependent (hi : i < endIndex) (g : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    let v := b.turnView hi hl hu
    ∀ t : UnitTorus, ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ ε₀ ∧
      b.SpinPair hi v t g S

structure SpinStable (hi : i < endIndex) (v : View (b.grid.cells ⟨i,hi⟩) A θ)
    (t : UnitTorus) (g κ Y : ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice (div_pos positive (by norm_num : (0:ℝ) < 128)) ≤ A
  wide : 24 ≤ κ*D₀
  size : 0 ≤ Y
  cost : decayVolume positive * Y ≤ (K₀)/16
  point_cost : cellPrice A D₀ * Y ≤ (K₀)/16
  regular : ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ ε₁ ∧
    (∀ᵐ z ∂ν₀, z ∉ S → v.Pattern t D₀ g κ Y (b.turnTest i z)) ∧ b.SpinPair hi v t g S

omit [Nonempty Ω] in
theorem spin_stable (hi : i < endIndex) (hA : 1 ≤ A)
    (htr : b.SpinTrack i g) (ht : b.SpinIndependent hi g)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (t : UnitTorus) :
    ∃ κ Y, b.SpinStable hi (b.turnView hi hl hu) t g κ Y := by
  obtain ⟨κ,Y,hk,hdec,hw,hY,_,_,hp,hq,hr⟩ := htr
  obtain ⟨S,hS,hμ,hz⟩ := hr hi hl hu t
  obtain ⟨T,hT,hν,hz'⟩ := ht hl hu t
  refine ⟨κ,Y,hk,hdec,hw,hY,hp,hq,S ∪ T,hS.union hT,?_,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add hμ hν).trans ?_)
    rw [← two_mul]
    have he : 2 ≤ Real.exp (256*A) :=
      le_trans (by linarith only [hA]) (Real.add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by ring)
  · filter_upwards [hz] with z h₁ h₂
    exact h₁ (fun a => h₂ (Or.inl a))
  intro j
  filter_upwards [hz' j] with z h₁ h₂ h₃
  exact h₁ (fun a => h₂ (Or.inr a)) (fun a => h₃ (Or.inr a))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
