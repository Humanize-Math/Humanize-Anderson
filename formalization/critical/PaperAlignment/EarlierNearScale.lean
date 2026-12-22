import PaperAlignment.EarlierNearBound
import Critical.AlarmMassInitial

/-! Comparing the motion scale with the current height H_i. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal


variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open FreeSum
variable {X : TangentV} {H δ : ℝ}



theorem earlier_major_scale (hj : j ≤ endIndex) (hl : l ≤ endIndex)
    (hH : 0 ≤ H) (hZ : 1 ≤ Y)
    (hs : rad l ≤ obsR) (hr : obsR / rad j ≤ Y) :
    d.paperMajor X H j ≤ Y*d.paperMajor X H l := by
  have ha := d.fit.pos (Nat.zero_le (endIndex))
  have hb := d.fit.pos hj
  have hc := d.fit.pos hl
  have hY := zero_lt_one.trans_le hZ
  have hh : 0 ≤ d.paperHeight X H :=
    (add_nonneg hH (mul_nonneg (Real.rpow_nonneg (by positivity) _) (d.charge_nn hj X))).trans
      (d.paperHeight_le hj X H)
  have he : (r₀) / rad j ≤ Y*((r₀) / rad l) := by
    have hu := (div_le_iff₀ hb).mp hr
    calc
      _ = (rad l / rad j)*((r₀) / rad l) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr (hs.trans hu)) (by positivity)
  unfold paperMajor
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity) he
    (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_) hh
  rw [Real.mul_rpow hY.le (by positivity)]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ (by norm_num : (1:ℝ)/4 ≤ 1)) (by positivity)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem earlier_movement_discount : (allowance N θ)^6 * (N^θ)⁻¹ ≤ 1 := by
  have hθ := d.fit.power
  have hN := d.fit.positive
  have hN' := zero_lt_one.trans hN
  rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,allowance,←Real.rpow_mul_natCast hN'.le]
  exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num; linarith only [hθ])

theorem earlier_motion_estimate (hj : j ≤ endIndex) (hl : l ≤ endIndex)
    (hH : 0 ≤ H) (hZ : 1 ≤ Y) (hδ : δ ≤ 2)
    (hs : rad l ≤ obsR) (hr : obsR / rad j ≤ Y) :
    d.motionHeight X H j (obsR) κ δ ≤
      98*packing (κ/2)*Y^3*N^2*d.paperMajor X H l := by
  have hY := zero_lt_one.trans_le hZ
  have hN := d.fit.positive
  have hN' := zero_lt_one.trans hN
  have hn := d.fit.pos hj
  have hk := packing_nonneg (κ/2)
  have hh := (d.charge_nn hj X).trans (d.charge_le_paperMajor hj X hH)
  have h₁ : (2*(obsR/rad j+2)+1)^2 * (allowance N θ)^6 * (N^θ)⁻¹ ≤ (7*Y)^2 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (sq_nonneg _) d.earlier_movement_discount).trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [hZ,hr]) 2)
  have h₂ : N^δ ≤ N^(2:ℕ) := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hN.le hδ
  have h₃ := d.earlier_major_scale (X:=X) hj hl hH hZ hs hr
  have h₄ := mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _)
  unfold motionHeight
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h₄ hk)
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)) (by positivity)
    (by positivity)).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary