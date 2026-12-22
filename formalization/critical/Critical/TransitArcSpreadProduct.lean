import Critical.TransitArcSpreadDual
import Critical.TransitArcSpreadCells

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadProductSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

variable {G₂ F₁ : Ω → E₀} {D₀ : ℝ} {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

variable {f g : Fin b.n → Ω → E₀}

structure PairedCells (ν : ProbabilityMeasure Ω) (b : Seed.Cover w)
    (f g : Fin b.n → Ω → E₀) (A B D κ : ℝ) : Prop where
  positive : 0 ≤ A ∧ 0 ≤ B
  first : ∀ i, FourthLeg ν (f i) A
  second : ∀ i, FourthLeg ν (g i) B
  far : ∀ i j, D*w ≤ dist (b.center i) (b.center j) →
    ∃ U V U' V' : Ω → E₀,
      IndepFun (fun z => (U z,V z)) (fun z => (U' z,V' z)) (ν : Measure Ω) ∧
      PairedNear ν (f i) (g i) A B (clusterTail w κ (dist (b.center i) (b.center j))) U V ∧
      PairedNear ν (f j) (g j) A B (clusterTail w κ (dist (b.center i) (b.center j))) U' V'

theorem PairedCells.cluster (h : PairedCells ν b f g A B D₀ κ) (p : ℝ) :
    Clustered μ₀ b (fun i => weightedInner p (f i) (g i)) (2*|p| *A*B) D₀ κ := by
  obtain ⟨ha,hb⟩ := h.positive
  have ht : |p| * A*B ≤ 2*|p| *A*B := by
    exact (le_mul_of_one_le_left (by positivity) one_le_two).trans_eq (by ring)
  refine ⟨by positivity,fun i => ((h.first i).pair (h.second i) p).increase ht,?_⟩
  intro i j hij
  obtain ⟨U,V,U',V',hu,h₁,h₂⟩ := h.far i j hij
  exact ⟨weightedInner p U V,weightedInner p U' V',paired_reading_indep p hu,
    (h₁.left.pair h₁.right p).increase ht,(h₂.left.pair h₂.right p).mem,
    h₁.left.pair_diff (h.second i) h₁.first h₁.second p,
    h₂.left.pair_diff (h.second j) h₂.first h₂.second p⟩

def Legs (ν : ProbabilityMeasure Ω) (b : Seed.Cover w)
    (F G : Ω → E₀) (A B D κ : ℝ) : Prop :=
  PairedCells ν b (fun i z => slice b i (F z)) (fun i z => slice b i (G z)) A B D κ

theorem Legs.split (h : Legs ν b F G₁ A B D₀ κ) (hd : 0 < D₀) (hk : 0 < κ)
    (hp : (2*|p/w^2| *A*B)^2*clusterCost D₀ κ ≤ ρ^2) :
    SplitBound μ₀ b p F G₁ ρ := by
  refine ⟨_,D₀,κ,hd,hk,hp,?_⟩
  have he : splitInner b p F G₁ = fun i => weightedInner (p/w^2)
      (fun z => slice b i (F z)) (fun z => slice b i (G₁ z)) := by
    funext i z
    rw [splitInner,weightedInner,slice_inner,div_mul_eq_mul_div]
  rw [he]
  exact PairedCells.cluster h _

end Critical.LinearFlow.Meter
