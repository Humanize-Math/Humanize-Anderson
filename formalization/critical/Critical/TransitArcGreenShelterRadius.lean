import Critical.TransitArcGreenBuffer
import Critical.SpatialRestartLadder
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterRadiusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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


include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shelter_radius {i : ℕ} (hj : j < endIndex) (hi : i ≤ j)
    (hu : (rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ))
    (hr : rad j ≤ A^17*rad i) (hχ : 1 ≤ χ*A) (ha : bufferPrice m φ B ≤ A)
    (hlate : A^62*s.startTime ≤ (rad j)^2) :
    (∀ l < ind (j+1), ind i ≤ l →
      max s.buffer (sensorRadius s (ind j)) ≤ χ*Real.sqrt (s.grid.t (l+1))) ∧
    (∀ l < ind (j+1), ind i ≤ l → rad (j+1) ≤ A^18*Real.sqrt (s.grid.t (l+1))) := by
  have ha₀ := s.pos
  have ha₁ := d.fit.positive.le.trans d.fit.low
  have ht := d.fit.pos (hi.trans hj.le)
  have ht' := d.fit.pos hj.le
  have hc : A^28*s.startTime ≤ (rad i)^2 := by
    have hh := hlate.trans (pow_le_pow_left₀ ht'.le hr 2)
    rw [mul_pow,←pow_mul,show (62:ℕ) = 17*2+28 by decide,pow_add,mul_assoc] at hh
    exact le_of_mul_le_mul_left hh (by positivity)
  have hk := d.restart_level_open (k:=j+1) hj
  have hb := (late_buffer s ((Nat.zero_le _).trans_lt hk) ha ht hc).1
  have hσ : sensorRadius s (ind j) ≤ rad i/A := by
    have h₁ : Real.sqrt (s.grid.t (ind j+1)) ≤ A*rad j := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, (d.level_bound hj.le).trans ?_⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ ha₁ (by decide)) (sq_nonneg _)
    have h₂ : Real.sqrt (s.grid.t (ind j+1)) ≤ A^19*rad i := by
      refine (h₁.trans (mul_le_mul_of_nonneg_left hr ha₀.le)).trans ?_
      rw [←mul_assoc,←pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha₁ (by decide)) ht.le
    unfold sensorRadius
    refine (div_le_div_of_nonneg_right h₂ (by positivity)).trans_eq ?_
    rw [pow_succ A 19]
    field_simp
    ring
  have h₀' (l : ℕ) (hl : l < ind (j+1)) (h : ind i ≤ l) :
      rad i ≤ Real.sqrt (s.grid.t (l+1)) :=
    Real.le_sqrt_of_sq_le (d.level_square (hi.trans hj.le) h (hl.trans hk))
  constructor
  · intro l hl h
    have hx : rad i/A ≤ χ*Real.sqrt (s.grid.t (l+1)) := by
      rw [div_le_iff₀ ha₀,mul_right_comm]
      exact (h₀' l hl h).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hχ)
    have hh := hb.trans (div_le_div_of_nonneg_left ht.le ha₀
      (le_self_pow₀ ha₁ (by decide : (13:ℕ) ≠ 0)))
    exact (max_le hh hσ).trans hx
  intro l hl h
  have hprod : N^(1/10000:ℝ) ≤ A :=
    (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le (by norm_num : (1:ℝ)/10000 ≤ 1)).trans
      ((Real.rpow_one N).le.trans d.fit.low)
  have hn : rad (j+1) ≤ A*rad j := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact ((div_le_iff₀ (by positivity)).mp (hu.trans hprod)).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ ha₁ (by decide)) (sq_nonneg _))
  refine (hn.trans (mul_le_mul_of_nonneg_left hr ha₀.le)).trans ?_
  rw [←mul_assoc,←pow_succ']
  exact mul_le_mul_of_nonneg_left (h₀' l hl h) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
