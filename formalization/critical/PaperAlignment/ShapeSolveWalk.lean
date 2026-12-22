import PaperAlignment.ShapeSolveRow
import PaperAlignment.ShapeSolveTravel

/-! Reconstruct the physical two and three point prices from calibrated tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveWalkOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ENNReal
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual
variable {k i l : ℕ}

open Classical in
def normalization (A σ g : ℝ) (X : Bloc) :=
  if X = 0 then 1 else max |X.1| (‖(directionAt σ g X).2.1‖ / Real.exp (8*A))

theorem normalization_one (hk : X.1 = 1)
    (hu : ‖(directionAt σ g X).2.1‖ ≤ Real.exp (8*A)) : normalization A σ g X = 1 := by
  unfold normalization
  split
  · rfl
  rw [hk,abs_one,max_eq_left ((div_le_one (Real.exp_pos _)).mpr hu)]

local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

def responseValue (hk : k ≤ endIndex) (X : Bloc) (Y : Rows Ω A)
    (l : ℕ) (z : ℕ → Ω) :=
  scanScale X • (board.pack hk Y).response l z

theorem responseValue_mem (hk : k ≤ endIndex) (X : Bloc) (Y : Rows Ω A) (hl : l ≤ F.grid.k) :
    MemLp (responseValue board hk X Y l) 128 ((ν₀).restrict ((stageRoom).safe l)) := by
  have hh := (board.pack hk Y).moment (by decide : (128:ℕ) ≠ 0) hl
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hh
  change MemLp (scanScale X • (board.pack hk Y).response l) 128 _
  exact hh.const_smul (scanScale X)

def scanRow (hk : k < endIndex) (X : Bloc) (Y : Rows Ω A) : Shot.Row Ω A :=
  let p := (F.pinned r₀).scheduled board.fit board.small hk.le
  (fed_row p (stageRoom) board.room (responseValue board hk.le X Y (indices k))
    (responseValue_mem board hk.le X Y p.bound) board.measured (board.safe k hk)
    (rad 0) (rad k) (M*Real.log N) X (scanScale X)).choose

def motionRows (X : Bloc) : ℕ → Rows Ω A
  | 0 => 0
  | k+1 =>
      let Y := motionRows X k
      if hk : k < endIndex then Function.update Y k (scanRow board hk X Y) else Y

theorem scan_kept (X : Bloc) (hi : i < k) :
    motionRows board X k i = motionRows board X (i+1) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · rw [he]
    rw [motionRows]
    split
    · rw [Function.update_of_ne he,ih (by omega)]
    exact ih (by omega)

def shapeMotion (hk : k ≤ endIndex) (X : Bloc) := board.pack hk (motionRows board X k)

def fedValue (hk : k ≤ endIndex) (X : Bloc) := responseValue board hk X (motionRows board X k)

def feedback (hi : i < endIndex) (X : Bloc) :=
  fedReading ((stage).scheduled board.fit board.small hi.le) (stageRoom)
    (fedValue board hi.le X (indices i)) (rad 0) (rad i) (M*Real.log N) X

theorem motionRows_eq (hk : k ≤ endIndex) (X : Bloc) (hi : i < k) :
    ∀ᵐ z ∂ν₀, ∀ u, (motionRows board X k i).read u z = board.good.indicator
      (fun t => Shot.trim A (feedback board (hi.trans_le hk) X u t / scanScale X)) z := by
  rw [scan_kept board X hi,motionRows]
  simp only [dif_pos (hi.trans_le hk),Function.update_self]
  let p := (stage).scheduled board.fit board.small (hi.trans_le hk).le
  exact (fed_row p (stageRoom) board.room (fedValue board (hi.trans_le hk).le X (indices i))
    (responseValue_mem board _ X _ p.bound) board.measured (board.safe i (hi.trans_le hk))
    (rad 0) (rad i) (M*Real.log N) X (scanScale X)).choose_spec

end ShapeGauges
end Critical.Shield.Method.Vary
