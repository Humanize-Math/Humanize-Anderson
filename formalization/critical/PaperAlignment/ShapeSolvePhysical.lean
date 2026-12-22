import PaperAlignment.ShapeSolveTerminal
import PaperAlignment.ShapeSolveBridge
import PaperAlignment.ShapeSolveSmall

/-! A concrete terminal direction and the Gaussian response used by the law comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePhysicalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

def MeasuredBlocks (p : Tangent.Budget) (Z a b : ℝ) (Y : MatrixData) (c M' : ℝ) :=
  ∀ x, let X := Match.ShapeSolve.test p a b Y x
    ∀ j, ∀ hj : j < endIndex,
      let H := p.W j*(Readings.size Z x + peak p ((d₀).rows.series X))
      ShapeWindows board (shapeMotion board (Board.lagged hj) X)
        (-normalization A (rad 0) w.2.1.2.1 X) X j p.g H c M' ∧
        (installed_pair board.room board.fit board.small
          (upperValue board) (oldValue board) hj X).Paid p.g H

variable {board}
theorem MeasuredBlocks.accept {p : Tangent.Budget} {Z a b : ℝ} {Y : MatrixData}
    (h : MeasuredBlocks board p Z a b Y c M') :
    Windowed board (upperValue board) (oldValue board) p Z a b Y c M' := by
  intro x X j hj H
  obtain ⟨hw,hp⟩ := h x j hj
  exact ⟨⟨_,_,_,_,shapeMotion board (Board.lagged hj) X,_,hw⟩,hp⟩

theorem physical_direction (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M) (hl : A ≤ -w.1),
      ∀ {c M' J R' C K B' : ℝ}, Reachable q N B τ c M' → MovingProbes m →
      w ∈ Plate β J A → 10*R' ≤ Cubic.allowanceScale N →
      Through ((F.pinned r₀).rolling (-w.1) w.2.1) P (-A/100) (2*R') →
      Cubic.LargeScale N → Cubic.Afford N → τ ≤ 1/400000 →
      PointRoom N → 1 ≤ C → Reading.charge ≤ C → 0 ≤ K → B' ≤ Real.exp (-w.1) →
      Match.ShapeSolve.price C K ≤ A →
      ∀ (hr : Regime C N τ) (hg : 0 < w.2.1.2.1), w.2.1.2.1 ≤ 1 →
      ∀ hq : w.2.1.2.1^2 * (-w.1) ≤ 64,
      let g := w.2.1.2.1
      let d := shapeSensor board.room board.fit board.small (upperValue board)
      Entry d.rows B' (K*(g^2)^2) (K/200*g^2) →
      (∀ a b Y, Centered d.rows B' (K*(g^2)^2) (K/200*g^2) a b Y →
        let hq' := (mul_le_mul_of_nonneg_left (board.fit.low.trans hl)
          (sq_nonneg g)).trans hq
        let p := (hr.geometry board.fit hg hq').budget hr.ready
        d.Initial p (g*N^(-1/50:ℝ)) a b Y ∧ MeasuredBlocks board p (g*N^(-1/50:ℝ)) a b Y c M') →
      ∃ u : State, d.Controlled C K (-w.1) g u ∧
        let V := Match.ShapeSolve.vector (Tangent.Radii.radius N A τ 0) g u
        upperValue board (Tangent.Radii.count N A τ) V =
          (shapeMotion board le_rfl V).response (F.grid.firstFace (-Critical.Budget.a*A)) := by
  filter_upwards [windowed_trials W φ ψ m B,eventually_ge_atTop (200:ℝ)]
    with A ha hA F r₀ N τ M w board hl c M' J R' C K B' hx hm hp hn' hy hn ht hu
      hpt hc hd hK hB hP hr hg hg' hq g d he hf
  have hl' : A/2 ≤ -w.1 := by linarith only [hA,hl]
  have hq' := (mul_le_mul_of_nonneg_left (board.fit.low.trans hl) (sq_nonneg g)).trans hq
  have hz : 0 ≤ g*N^(-1/50:ℝ) := mul_nonneg hg.le
    (Real.rpow_nonneg (zero_le_one.trans hr.ready.large) _)
  have hdir := d.shapedir_small hr hg hq hpt hc hd (hA.trans hl) hl hK hB he
    (fun a b Y h => ⟨(hf a b Y h).1, ha board hl' hx hm hp hn' hy hn ht hu hr hg hg' hq'
      (upperValue board) (oldValue board) hz (hf a b Y h).2.accept⟩)
  obtain ⟨u,h⟩ := hdir
  exact ⟨u,h,terminal_motion board hl (by linarith only [hA]) hP h⟩

end ShapeGauges
end Critical.Shield.Method.Vary
