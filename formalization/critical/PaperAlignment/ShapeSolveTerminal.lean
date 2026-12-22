import PaperAlignment.ShapeSolveWalk
import Critical.AnnulusHeatFirst
import PaperAlignment.ShapeChordSensor
import PaperAlignment.ShapeSweepJetSpeed

/-! The same walk supplies both endpoints of an annulus and the final law comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveTerminalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 220000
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

open Board (Rows)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual
variable {k i l : ℕ}


def upperValue (i : ℕ) (X : Bloc) :=
  fedValue board (min_le_right i (endIndex)) X (indices i)

def oldValue (i : ℕ) (X : Bloc) :=
  fedValue board (min_le_right (i+1) (endIndex)) X (indices i)

theorem upperValue_eq {i : ℕ} (hi : i ≤ endIndex) (X : Bloc) :
    upperValue board i X = fedValue board hi X (indices i) := by
  have hr {k} (hk : k ≤ endIndex) (he : k = i) :
      fedValue board hk X (indices i) = fedValue board hi X (indices i) := by
    subst k; rfl
  exact hr (min_le_right i (endIndex)) (min_eq_left hi)

theorem oldValue_eq {i : ℕ} (hi : i < endIndex) (X : Bloc) :
    oldValue board i X = fedValue board hi X (indices i) := by
  have hr {k} (hk : k ≤ endIndex) (he : k = i+1) :
      fedValue board hk X (indices i) = fedValue board hi X (indices i) := by
    subst k; rfl
  exact hr (min_le_right (i+1) (endIndex)) (min_eq_left hi)

local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)
open Tangent.Cylindrical Channel
theorem upperValue_zero (X : Bloc) : upperValue board 0 X = 0 := by
  rw [upperValue_eq board (Nat.zero_le _) X]
  let d := board.motion (Nat.zero_le (endIndex)) X
  funext z
  have he : d.perturb.average (d.offset : Measure UnitTorus) z = 0 := by
    unfold Tangent.Motion.average
    have hh : (fun t => d.perturb.raw t z) = fun _ => 0 :=
      funext fun t => board.motion_first X t z
    rw [hh,integral_zero]
  change normalization A (rad 0) w.2.1.2.1 X •
    ((stageRoom).jointRate (coord ((j₀)+1)) (indices 0) z
      (d.perturb.average (d.offset : Measure UnitTorus) z)) = 0
  rw [he,map_zero,smul_zero]

open Match.ShapeSolve
variable {K : ℝ} {x : State}

theorem terminal_motion (hL : A ≤ -w.1) (hA : 64 ≤ A) (hP : Match.ShapeSolve.price C K ≤ A)
    (hc : (shapeSensor board.room board.fit board.small (upperValue board)).Controlled C K
      (-w.1) w.2.1.2.1 x) :
    let V := Match.ShapeSolve.vector (rad 0) w.2.1.2.1 x
    upperValue board (endIndex) V = (shapeMotion board le_rfl V).response (j₀) := by
  intro V
  obtain ⟨hg,_,hv⟩ := speed_bound (u:=x) (stageRoom) hL hA hP hc.1 hc.2.1 hc.2.2.1
  have he : indices (endIndex) = j₀ := by
    have hu : Real.log (rad (endIndex)) = -Critical.Budget.a*A := by
      rw [radius,if_neg (lt_irrefl _),Real.log_exp]
      unfold Critical.Budget.a
      ring
    exact congrArg F.grid.firstFace hu
  have hs : normalization A (rad 0) w.2.1.2.1 V = 1 := by
    apply normalization_one rfl
    rw [show directionAt (rad 0) w.2.1.2.1 V = (0,x,0) from
      velocity_vector (board.fit.pos (Nat.zero_le _)) hg x]
    exact (norm_fst_le ((0,x,0) : Input).2).trans ((norm_snd_le ((0,x,0) : Input)).trans hv)
  rw [upperValue_eq board le_rfl V,he]
  funext z
  change normalization A (rad 0) w.2.1.2.1 V • _ = _
  rw [hs,one_smul]
  rfl

end ShapeGauges
end Critical.Shield.Method.Vary
