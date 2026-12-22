import PaperAlignment.PowerCrudeFreeRelay
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem power_scale (L : ℝ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → Real.exp (-A) ≤ N^(-L) := by
  filter_upwards [(tendsto_exp_div_rpow_atTop L).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with N hp hn
  intro A hA
  rw [Real.exp_neg,Real.rpow_neg hn.le]
  exact inv_anti₀ (by positivity)
    (((one_le_div (Real.rpow_pos_of_pos hn L)).mp hp).trans (Real.exp_le_exp.mpr hA))

include d in
/-- The exponentially small lower bound on the incoming control suffices
for reusing the estimates with a smaller control at the transport step. -/
theorem power_velocity (hY : 0 ≤ H) (hX : Real.exp (-A)*(Real.exp (-A)*‖X‖) ≤ H) :
    ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H ∧
    (forward (r₀) w.2.1.2.1 X ≠ 0 → Shot.factor A (r₀) w.2.1.2.1 X ≤ Real.exp (8*A)*H) := by
  let T := Real.exp A
  have ha := d.fit.positive.le.trans d.fit.low
  have ht : 2 ≤ T := by unfold T; linarith only [ha,Real.add_one_le_exp A]
  have hr : (T^3)⁻¹ ≤ (r₀) := by
    unfold T
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    push_cast
    exact (Real.exp_le_exp.mpr (by linarith only [d.fit.low])).trans d.fit.origin.1
  have hg : T⁻¹ ≤ w.2.1.2.1 := by
    unfold T
    rw [←Real.exp_neg]
    exact (h₀).annular_coupling ha
  have hnorm : ‖X‖ ≤ Real.exp (2*A)*H := by
    rw [←mul_assoc, ←Real.exp_add,show -A + -A = -(2*A) by ring,Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)] at hX
    exact hX
  have hvel : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (8*A)*H := by
    refine ((matched_forward ht hr hg X).trans
      (mul_le_mul_of_nonneg_left hnorm (by unfold T; positivity))).trans_eq ?_
    unfold T
    rw [←Real.exp_nat_mul,←mul_assoc,←Real.exp_add]
    norm_num
    ring_nf
    exact Or.inl trivial
  refine ⟨hvel.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [ha])) hY),?_⟩
  intro hv
  rw [Shot.factor,if_neg hv,max_le_iff,←Real.norm_eq_abs]
  refine ⟨(norm_fst_le X).trans (hnorm.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [ha])) hY)),?_⟩
  exact (div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith only [ha]))).trans hvel

end Board
end Gauge
end Critical.Shield.Method.Vary
end
