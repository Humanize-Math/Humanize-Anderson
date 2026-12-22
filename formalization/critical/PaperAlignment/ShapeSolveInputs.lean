import PaperAlignment.ShapeSolveKernel
import PaperAlignment.ShapeSolveVanish
import PaperAlignment.ShapeSolveJump

/-! The three local inputs to the transport inequality and the marked derivative window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveInputsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PriceInputs (p : Tangent.Budget) (Z a b : ℝ) (Y : MatrixData) (c M' K : ℝ) :=
  ∀ x, let X := Match.ShapeSolve.test p a b Y x
    ∀ j, ∀ hj : j < endIndex,
      let H := p.W j*(Readings.size Z x + peak p ((d₀).rows.series X))
      ShapeDirections board (shapeMotion board (Board.lagged hj) X)
        (-normalization A (rad 0) w.2.1.2.1 X) X j p.g H c M' ∧
        (X ≠ 0 → FreeRep board hj X p.g H K ∧ ColumnRep board hj X H ∧ LocalBill board hj X H)

theorem marked_of_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M C K : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      (board.room.self_of_nhds).data.g ≤ 1 → Board.KernelAffordable β N τ K →
      ∀ (hr : Regime C N τ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b c M' : ℝ} {Y : MatrixData},
      |a| ≤ Real.exp A → |b| ≤ Real.exp A → ‖Y‖ ≤ Real.exp A →
      let z := hr.geometry board.fit hg hq
      let p := z.budget hr.ready
      PriceInputs board p z.size a b Y c M' K →
      MarkedBlocks board p z.size a b Y c M' := by
  filter_upwards [physical_jump_bound W φ ψ m B]
    with A ha F r₀ N τ M C K w board hl ht hb hr hg hq a b c M' Y h₁ h₂ h₃ z p h
  intro x X j hj H
  obtain ⟨hw,hh⟩ := h x j hj
  refine ⟨hw,?_⟩
  by_cases hx : X = 0
  · have he := physical_idle board hj hr p.g H
    rw [← hx] at he
    exact he
  let d := shapeSensor board.room board.fit board.small (upperValue board)
  have hv : ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
    shape_request board hr hg hq h₁ h₂ h₃ d x hj.le
  have hn := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have hm := physical_admissible board hj hr X
  obtain ⟨hf,hu,he⟩ := hh hx
  exact ⟨fun y => ⟨hm.free y,price_free_rep hf hg hb.1 y⟩,
    fun y => ⟨hm.green y,price_column_rep hu hb.2 hn y⟩,
    fun y => ⟨hm.insertion y,ha board hl ht hx hv hj hr he y⟩⟩

#print axioms marked_of_prices

end ShapeGauges
end Critical.Shield.Method.Vary
end
