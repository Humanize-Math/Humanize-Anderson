import PaperAlignment.ShapeMovedHigh
import PaperAlignment.ShapeSolveScalable
import PaperAlignment.ShapeSolveScalableHigh
import PaperAlignment.ShapeSolveCertified
import PaperAlignment.ShapeMovedDepth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedFullOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedFullSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedFullBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


def Full (X : Bloc) (n : ℕ) (H c : ℝ) : Prop :=
  ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H ∧
  (∀ l ≤ F.grid.k, Capped ν₀ n (inputJet (stageRoom) (rad 0) X l)
    (Real.exp (c*A)*H)) ∧
  ∀ {k} (hk : k ≤ endIndex) (l : ℕ), l ≤ F.grid.k →
    Capped ν₀ n (fedValue board hk X l) (Real.exp (c*A)*H)

theorem full_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      (board.room.self_of_nhds).data.g ≤ 1 →
      ∀ {X : Bloc} {H : ℝ},
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      Full board X 128 H (historyExponent m+52) ∧ Full board X 256 H (historyExponent m+52) := by
  filter_upwards [shape_jet_full (by decide : 0 < (128:ℕ)) W φ ψ m B hM,
    shape_jet_full (by decide : 0 < (256:ℕ)) W φ ψ m B hM,
    shape_scalable W φ ψ m B,shape_scalable256 W φ ψ m B]
    with A ha hb hc hd F r₀ N τ M w d hl ht X H hv
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have he : Real.exp ((historyExponent m+27)*A)*H ≤ Real.exp ((historyExponent m+52)*A)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(F.pinned r₀).pos])) hh
  have h₁ := hc d hl ht hv
  have h₂ := hd d hl ht hv
  exact ⟨⟨h₁.1,fun _ hi => (ha d.room.self_of_nhds hl ht hi hv).mono he,h₁.2.2⟩,
    ⟨h₂.1,fun _ hi => (hb d.room.self_of_nhds hl ht hi hv).mono he,h₂.2.2⟩⟩


def current (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) :=
  fedRow ((stage).scheduled board.fit board.small hi) (stageRoom)
    (fedValue board hk X (indices i)) (rad 0) X

theorem current_eq (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :
    current board hi hk X z = Shot.sandwich (board.site hi) z (forward (rₓ) w.2.1.2.1 X).2.1
      (totalMotion board hk X (indices i) z) := rfl

theorem live_mem (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) :
    MemLp (current board hi hk X) 128 (board.pointLaw i) := by
  let p := (stage).scheduled board.fit board.small hi
  exact fedRow_mem p (stageRoom) board.room (fedValue board hk X (indices i))
    (responseValue_mem board hk X (motionRows board X k) p.bound) (rₓ) X

variable {board}
theorem Full.supplied {n : ℕ} (a : Full board X n H c) (hn : 0 < n)
    (hk : k ≤ endIndex) {l : ℕ} (hl : l ≤ F.grid.k) :
    Capped ν₀ n (totalMotion board hk X l) (2*(Real.exp (c*A)*H)) := by
  rw [two_mul]
  exact (a.2.1 l hl).add (a.2.2 hk l hl) hn.ne'

theorem Full.supplied128 (a : Full board X 128 H c)
    (hk : k ≤ endIndex) {l : ℕ} (hl : l ≤ F.grid.k) :
    Capped ν₀ 128 (totalMotion board hk X l) (2*(Real.exp (c*A)*H)) :=
  a.supplied (by decide) hk hl


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end