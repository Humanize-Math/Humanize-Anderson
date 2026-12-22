import PaperAlignment.PowerCrudeFreeCanonical
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

theorem power_reserve (hn : 8 ≤ N) (ha : N ≤ A)
    (ht : θ ≤ 1/5000) (hh : 0 ≤ H) :
    2*(reserve N H + Real.exp (-2*A)*H) ≤ (N^θ)⁻¹*H := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hpos := zero_lt_one.trans_le hn'
  have hu : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ (N^θ)⁻¹ := by
    rw [←Real.rpow_add hpos,←Real.rpow_neg hpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [ht])
  have he : Real.exp (-2*A) ≤ (N^θ)⁻¹ / 8 := by
    have hl : N ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
    have h₁ : N^θ ≤ N := (Real.rpow_le_rpow_of_exponent_le hn'
      (show θ ≤ 1 by linarith only [ht])).trans_eq (Real.rpow_one _)
    rw [show -2*A = -(A+A) by ring,Real.exp_neg,Real.exp_add,div_eq_mul_inv,←mul_inv]
    exact inv_anti₀ (by positivity)
      (mul_le_mul (h₁.trans hl) (hn.trans hl) (by norm_num) (Real.exp_pos _).le)
  unfold reserve
  linarith only [mul_le_mul_of_nonneg_right hu hh,mul_le_mul_of_nonneg_right he hh,
    show 0 ≤ (N^θ)⁻¹*H by positivity]

theorem power_cost (hj : j ≤ endIndex) (X : TangentV) (hn : 8 ≤ N) (hθ : 0 < θ) (hg : 0 < g)
    (ht : θ ≤ 1/5000) {U : ℝ} (hu : 0 ≤ U) :
    let Y := d.physicalReadings.D j X + U
    2*(d.propagationCost X j g + reserve N Y + Real.exp (-2*A)*Y) ≤
      3*d.propagationCost X j g + U := by
  intro Y
  have hd := (d.reading_nonnegative X j hj).1
  have hp := Real.one_le_rpow d.fit.positive.le hθ.le
  have h₁ : (N^θ)⁻¹*d.physicalReadings.D j X ≤ d.propagationCost X j g := by
    unfold propagationCost
    refine le_trans (le_add_of_nonneg_right (show 0 ≤ |d.physicalReadings.b j X|/g by positivity)) ?_
    have hN := zero_lt_one.trans d.fit.positive
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hp (by norm_num))
  have h₂ : (N^θ)⁻¹*U ≤ U :=
    mul_le_of_le_one_left hu (inv_le_one_of_one_le₀ hp)
  have he := power_reserve hn d.fit.low ht (show 0 ≤ Y from add_nonneg hd hu)
  unfold Y at he ⊢
  linarith only [h₁,h₂,he]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
