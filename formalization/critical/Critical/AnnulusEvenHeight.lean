import Critical.AnnulusEvenTrial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenHeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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


open Shot.Backheat




theorem match_size {Z T : ℝ} (ht : 1 ≤ T) (hz : (T^2)⁻¹ ≤ Z)
    (x : TangentV) : (T^2)⁻¹ * ‖x‖ ≤ Readings.size Z x := by
  have ht' := zero_lt_one.trans_le ht
  have hz' := (inv_nonneg.mpr (sq_nonneg T)).trans hz
  have hh : ‖x.2‖ ≤ expense x.2.1 x.2.2.1 ‖x.2.2.2‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs,Tangent.expense,abs_of_nonneg (norm_nonneg _)]
    refine max_le ?_ (max_le ?_ ?_) <;>
      linarith only [abs_nonneg x.2.1,abs_nonneg x.2.2.1,norm_nonneg x.2.2.2]
  have h₁ : (T^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht)
  rw [Prod.norm_def,mul_max_of_nonneg _ _ (by positivity),Readings.size]
  refine max_le ?_ ?_
  · rw [mul_comm,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans
      (le_add_of_nonneg_right (expense_nonneg _ _ _))
  exact ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans hh).trans
    (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hz'))

theorem request_norm (p : Tangent.Budget) {Z T : ℝ} (x X : TangentV)
    (ht : 1 ≤ T) (hz : (T^2)⁻¹ ≤ Z) (hw : (T^3)⁻¹ ≤ p.W j) :
    ‖x‖ ≤ T^5*d.request p Z x X j := by
  have hh := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at hh
  have hp := (d.reading_nonnegative X 0 (Nat.zero_le _)).1.trans hh
  have ht' := zero_lt_one.trans_le ht
  rw [←inv_mul_le_iff₀ (show 0 < T^5 by positivity),request]
  refine le_trans ?_ (mul_le_mul hw
    ((match_size ht hz x).trans (le_add_of_nonneg_right hp))
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (norm_nonneg _))
    ((by positivity : 0 ≤ (T^3)⁻¹).trans hw))
  exact le_of_eq (by ring)

theorem weight_lower {r t T : ℝ} (ht : 1 ≤ T) (hr : (T^3)⁻¹ ≤ r)
    (hu : 0 < t) (hs : t ≤ 1) :
    (T^3)⁻¹ ≤ (r/t)^(1/4:ℝ) := by
  have ht' := zero_lt_one.trans_le ht
  have hr' := (inv_pos.mpr (by positivity : 0 < T^3)).trans_le hr
  have hx : (T^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht)
  have he : (T^3)⁻¹ ≤ r/t := hr.trans ((le_div_iff₀ hu).mpr (mul_le_of_le_one_right hr'.le hs))
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/4))
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
    (by positivity : 0 < (T^3)⁻¹) hx (by norm_num : (1/4:ℝ) ≤ 1)

end Board
end Gauge
end Critical.Shield.Method.Vary
