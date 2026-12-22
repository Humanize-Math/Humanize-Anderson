import PaperAlignment.ShapeSolveSwitch
import PaperAlignment.ShapeSolvePartial
import Critical.TangentFlowSpacePairExercise

/-! Reconstruct the physical two and three point prices from calibrated tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveLocalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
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

def LocalTests (X : Bloc) (j : ℕ) (g H : ℝ) :=
  (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      ∀ hl : l ≤ F.grid.k, ∃ U a, ∃ p : Shot.MotionData (stage) U,
      p.Transports ((stageRoom).contact hl hx).G ∧
      Valid ν₀ (shapeAdjusted (stageRoom) U a hl hx (rad 0) X) (radiusTime b) g H
        (Cubic.allowanceScale N)) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), ∀ hl : l < F.grid.k,
      fullShapeCost (stageRoom) hl (rad 0) X g H (grading N) (Cubic.allowanceScale N)

variable {board}
theorem LocalTests.quote (r : LocalTests board X j (w.2.1.2.1) H)
    (hj : j < endIndex) (hr : Regime C N τ) (hx : Reachable q N B τ c M')
    (hs : ReadySwitch (stage)) (hm : MovingProbes m)
    (hg : 0 ≤ w.2.1.2.1) (hu : w.2.1.2.1 ≤ 1) (hh : 0 ≤ H) (hn : 1 ≤ Cubic.allowanceScale N)
    (hp : w ∈ Plate β J A) (hn' : 10*R' ≤ Cubic.allowanceScale N)
    (hy : Through ((stage).rolling (-w.1) w.2.1) P (-A/100) (2*R')) :
    Quoted (N:=N) (τ:=τ) (stageRoom) X j (w.2.1.2.1) H (Cubic.allowanceScale N)
      (fun _ => grading N) := by
  refine ⟨zero_le_one.trans hn,le_rfl,board.total_duration hx hr hj,?_,?_⟩
  · intro l hl b ht he
    have hl' : l ≤ F.grid.k := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
    obtain ⟨U,a,p,ht',hv⟩ := r.1 l hl b ht he hl'
    have h₁ := thermal_shape (stageRoom) board.room hm hl' ht (rad 0) X ht' hv
      (zero_le_one.trans hn) hg hh
    refine ⟨h₁.1,h₁.2,?_⟩
    have htime : b ≤ -A/100 := by
      refine he.2.trans ((Real.log_le_iff_le_exp (board.fit.pos hj)).mpr
        ((board.fit.brackets hj).2.trans (Real.exp_le_exp.mpr ?_)))
      exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) board.fit.width.le)
    have hvar : ((stage).rolling (-w.1) w.2.1).i.variance = (w.2.1.2.1)^2 := by
      rw [← (stage).fixed_rolling hp.1]
      exact congrArg (·^2) (values ((stage).pos.trans_le hp.1) w.2.1 hp.2.2.toInside).2.1
    have h₀ := (stageRoom).records_height hp.1 hl' ht (rad 0) X
    have h₂ := hy l hl' b ht htime
    rw [hvar] at h₂
    exact h₀.le.trans (h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hn']) (sq_nonneg _)))
  intro l hl
  have hl' : l < F.grid.k := hl.2.trans_le ((stage).scheduled board.fit board.small hj).bound
  have hQ : 40 ≤ Real.exp A := by linarith only [hs.1,Real.add_one_le_exp A]
  exact thermal_shape_jump (stageRoom) board.room hl' hQ
    (hs.2.2 (stageRoom) hl'.le (F.grid.arc_right l)) (hs.2.2 (stageRoom) hl' (F.grid.arc_left (l+1)))
    (board.graded_jump hx) (Board.cube_lower (stageRoom) hs.1) hu hh hn (r.2 l hl hl') hg

end ShapeGauges
end Critical.Shield.Method.Vary
