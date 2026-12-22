import PaperAlignment.ShapeSolveCollected
import PaperAlignment.ShapeSolvePulses
import PaperAlignment.ShapeSolveDirections

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveMeasureOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)

def MarkedBlocks (p : Tangent.Budget) (Z a b : ℝ) (Y : MatrixData) (c M' : ℝ) :=
  ∀ x, let X := Match.ShapeSolve.test p a b Y x
    ∀ j, ∀ hj : j < endIndex,
      let H := p.W j*(Readings.size Z x + peak p ((d₀).rows.series X))
      ShapeDirections board (shapeMotion board (Board.lagged hj) X)
        (-normalization A (rad 0) w.2.1.2.1 X) X j p.g H c M' ∧
        (installed_pair board.room board.fit board.small
          (upperValue board) (oldValue board) hj X).Paid p.g H

variable {board}

theorem MarkedBlocks.convert {p : Tangent.Budget} {Z a b D₀ c₁ : ℝ} {Y : MatrixData}
    (h : MarkedBlocks board p Z a b Y c M') (hg : p.g = w.2.1.2.1)
    (hd : Room.Collected W (Critical.TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) m B J R' D₀ c₁ N)
    (hF : 1 ≤ D₀) (hn : 100 ≤ Real.log N)
    (hp : w ∈ Plate β J A) (hv : Through ((stage).rolling (-w.1) w.2.1) P (-A/100) (2*R'))
    (hq : 2*Real.pi/β ≤ N) (ha : board.Pulses) :
    MeasuredBlocks board p Z a b Y (min c c₁) (max M' D₀) := by
  intro x X j hj H
  obtain ⟨hd',he⟩ := h x j hj
  refine ⟨?_,he⟩
  rw [hg] at hd' ⊢
  exact hd'.openings hj _ hd hF hn hp hv hq ha

theorem segment_measured (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M)) :
    ∀ᶠ R in atTop, ∀ {J : ℝ}, 0 < J → ∀ {c M' : ℝ}, 0 < c →
      ∃ c' D : ℝ, 0 < c' ∧ 1 ≤ D ∧
        ∀ᶠ N in atTop, ∀ {A : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {τ M : ℝ} {w : Input}
          (board : Board (F.pinned r₀) w N τ M), w ∈ Plate β J A →
          Through ((F.pinned r₀).rolling (-w.1) w.2.1) P (-A/100) (2*R) → τ ≤ 1/100000000 →
          Reachable q N B τ c' D ∧
          ∀ {p : Tangent.Budget} {Z a b : ℝ} {Y : MatrixData}, p.g = w.2.1.2.1 →
          MarkedBlocks board p Z a b Y c M' → MeasuredBlocks board p Z a b Y c' D := by
  filter_upwards [Board.segment_pulses W φ ψ m hB family hT hh hδ hβ hg,
      eventually_gt_atTop (0:ℝ)] with R hR hr J hj c M' hc
  obtain ⟨D,c₁,hD,hc₁,hd⟩ := Room.segment_collected W φ ψ m hB family hT hh
    (by linarith only [hδ,q.beta]) hβ hg hr hj
  have hc' : 0 < min c c₁ := lt_min hc hc₁
  have hD' : 1 ≤ max M' D := hD.trans (le_max_right _ _)
  refine ⟨_,_,hc',hD',?_⟩
  filter_upwards [hd,hR hj,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
      eventually_ge_atTop (2*Real.pi/β),Board.reachable q B hc' (zero_le_one.trans hD')]
    with N hd hP hn hq hx A F r₀ τ M w board hp hv ht
  have hL : -w.1 ≤ 2*A := by
    have hu := hp.2.1
    have h₀ : 1 ≤ A := board.fit.positive.le.trans board.fit.low
    linarith only [hu,h₀,Nat.floor_le (zero_le_one.trans h₀)]
  have ha : board.Pulses := hP r₀.property board hp hL hv
  refine ⟨hx ht,?_⟩
  intro p Z a b Y hpg h
  exact h.convert hpg (hd r₀.property) hD hn hp hv hq ha

end ShapeGauges
end Critical.Shield.Method.Vary
end
