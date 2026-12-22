import PaperAlignment.ShapeSolveReal
import PaperAlignment.ShapeSolveThermal
import Critical.TangentFlowReducedTrial

/-! In a block, the changing scalar mean is determined by the recorded lower face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveMeshOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure Faces (board₀ : Sensor ν₀ N A τ) : Prop where
  small : β ≤ 1/100000000
  mean : ∀ i ≤ endIndex, ∀ X, Cubic.paired ν₀ (shapeRecords h (rad 0) X (indices i) (rtime i)) =
    board₀.symbol i X
  slots : ∀ i ≤ endIndex, ∀ X, shapeRecords h (rad 0) X (indices i) (rtime i) = board₀.slots i X

variable {h}

theorem shape_order (hr : Regime c N τ) (hf : Fit N A τ) (hj : j < endIndex) :
    rtime j ≤ rtime (j+1) :=
  Real.log_le_log (hf.pos hj.le) ((one_le_div (hf.pos hj.le)).mp
    ((by norm_num : (1:ℝ) ≤ 16).trans (hr.bounds hf hj).1))

theorem shape_radius (hr : Regime c N τ) (ht : τ ≤ 1/400000) (hf : Fit N A τ)
    (hj : j < endIndex) {b : ℝ} (hb : b ≤ rtime (j+1)) :
    radiusTime b ≤ Cubic.allowanceScale N ^ 4 * (rad j)^2 := by
  have he : N^τ ≤ Cubic.allowanceScale N :=
    Real.rpow_le_rpow_of_exponent_le hr.ready.large ht
  have hp := hf.pos hj.le
  have hn := zero_lt_one.trans_le hr.ready.large
  have hh : rad (j+1) / rad j ≤ Cubic.allowanceScale N ^ 2 :=
    (hr.bounds hf hj).2.2.trans (pow_le_pow_left₀ (by positivity) he 2)
  refine (Cubic.time_order hb).trans ?_
  rw [radiusTime,Real.exp_log (hf.pos hj)]
  exact (pow_le_pow_left₀ (hf.pos hj).le ((div_le_iff₀ hp).mp hh) 2).trans_eq (by ring)

variable (h X)
include hw in
theorem shape_scalar_bound (board₀ : Sensor ν₀ N A τ) (hj : j < endIndex)
    (hn : Cubic.LargeScale N) (hr : Regime c N τ) (ht : τ ≤ 1/400000)
    {i : ℕ} (hi : i ≤ F.grid.k) {b : ℝ} (hb : b ≤ rtime (j+1))
    (hg : 0 ≤ g) (hh : 0 ≤ H)
    (he : rad j^2 * |Cubic.paired ν₀ (history i b) 0 - board₀.symbol j X 0| ≤
      Cubic.allowanceScale N ^ 4 * (g*H)) :
    radiusTime b*‖Cubic.avg ν₀ (history i b 0 0).tangent‖ ≤
      Cubic.tinyCost N*(board₀.meanBill j X+g*H) := by
  let z := Cubic.paired ν₀ (history i b) 0
  let r := Cubic.allowanceScale N
  have h₁ : 1 ≤ r := hn.one
  have h₂ : 0 < r := zero_lt_one.trans_le h₁
  have h₃ : rad j ^ 2*|board₀.symbol j X 0| ≤ board₀.meanBill j X := by
    have hz := (board₀.nonnegative X j hj.le).2.2
    rw [←abs_of_nonneg (sq_nonneg (rad j)),← abs_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) hz
  have h₄ := (show 0 ≤ rad j ^ 2 * |board₀.symbol j X 0| by positivity).trans h₃
  have h₅ : rad j ^ 2*|z| ≤ r^4*(g*H) + board₀.meanBill j X := by
    have hx := (mul_le_mul_of_nonneg_left (abs_add_le (z-board₀.symbol j X 0)
      (board₀.symbol j X 0)) (sq_nonneg (rad j)))
    rw [sub_add_cancel,mul_add] at hx
    exact hx.trans (add_le_add he h₃)
  rw [scalar_shape_actual h hw hi]
  refine (mul_le_mul_of_nonneg_right (shape_radius hr ht board₀.fit hj hb) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans ?_
  rw [← Cubic.LargeScale.power (zero_lt_one.trans_le hr.ready.large),mul_add,mul_add]
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide : 4 ≤ 10)) h₄
  have h₇ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide : 8 ≤ 10))
    (mul_nonneg hg hh)
  unfold r at h₆ h₇ ⊢
  linarith only [h₆,h₇]

end ShapeGauges
end Critical.Shield.Method.Vary
