import PaperAlignment.ShapeDriftEntry
import PaperAlignment.ShapeJumpRetained
import PaperAlignment.ShapeDriftSurvey
import Critical.TransitArcGreenSlot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftReceiveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "PT" => UnitTorus × UnitTorus
local notation "cell₀" => shapeCell board.room board.fit board.small
open Board Even

open Shot.Backheat Room Even.Pieces
variable {i l lo D d r f n o : ℕ} {a₁ L γ ρ : ℝ} {E : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (rad 0) X

def driftTicket (hj : j < endIndex) (X : Bloc) (l lo D : ℕ)
    (a₁ L : ℝ) (E : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℂ) : Prop :=
  ∃ Z : (ℕ → Ω) → ℝ, board.shapeNextCost (k:=j+1) hj X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
    ∀ᵐ z ∂board.pointLaw (j+1), z ∉ E → ‖Y z‖ ≤ scaling w A (rad 0) X * ‖Z z‖

def DriftLocalRows (hj : j < endIndex) (X : Bloc) (ρ H c : ℝ) (D : ℕ) : Prop :=
  let μ := board.pointLaw (j+1)
  let a := A^D*H
  let b := Real.exp (c*A)*H
  let r := (A^36)⁻¹*H
  ∀ p : PT,
    GreenPieces W μ ρ (driftReport board hj X p) a b r ∧
    GreenPieces W μ ρ ((d₀).sample (j+1) X p) a b r

theorem drift_local_rows (h : board.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : board.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A τ D 1)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^d * H)
    (hr : Regime C N τ) (hacc : (stage).Account (Real.exp (2*A)))
    (hR : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (h₂ : ShapeScalable256 board X H (historyExponent m+52))
    (hf : ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    {u : ℝ} (hrep : board.FrozenSurvey (j+1) f n u γ c E) (hc : historyExponent m+44 ≤ c)
    (hp : (A^(36+1))⁻¹*H + (Real.exp ((historyExponent m+54)*A)*H)*
      Real.exp (-((historyExponent m+54+1)*A)) ≤ (A^36)⁻¹*H)
    (hY : ∀ p : PT,
      driftTicket board h.last X l lo D a₁ L E (driftEntry board h.last (Nat.le_succ j) X p) ∧
      driftTicket board h.last X l lo D a₁ L E (driftEntry board h.last (i:=j+1) le_rfl X p)) :
    DriftLocalRows board h.last X (sensorRadius (stage) l) H (L+14) (Board.overhead τ D + d) := by
  let S := (stageRoom).safe (indices (j+1))
  have hS : MeasurableSet S := (stageRoom).safe_meas ((stage).scheduled board.fit board.small h.last).bound
  have he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+54+1)*A)) := by
    refine hrep.tail.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right (by linarith only [hc]) (stage).pos.le) (by norm_num)
  intro p
  have hh' := drift_pair_high board h.last hr hacc hR h₂ hf p
  dsimp only at hh'
  rw [drift_measure board (i:=j+1) h.last] at hh'
  have hy := hY p
  rw [driftEntry_lower,driftEntry_upper] at hy
  obtain ⟨⟨Y,hY,hY'⟩,⟨Z,hZ,hZ'⟩⟩ := hy
  exact ⟨board.shapeGreenPaidEntry h b hm hh hs ha hS hrep.measurable he hp hh'.1 hY hY',
    board.shapeGreenPaidEntry h b hm hh hs ha hS hrep.measurable he hp hh'.2 hZ hZ'⟩

end ShapeGauges
end Critical.Shield.Method.Vary
end
