import PaperAlignment.PowerCrudeFreePhysicalPeak
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCovPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem suppress_shift {E W : ℝ} (hn : 8 ≤ N) (ha : N ≤ A)
    (ht : θ ≤ 1) (hg : 0 < g) (hga : 1 ≤ g*A)
    (he : 0 ≤ E) (hh : Real.exp (-N)*E ≤ H)
    (hp : Real.exp (-N) ≤ W) :
    3*((N^θ)^(1/8:ℝ)*(Real.exp (-8*A)*E/g)) ≤ W*H := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hN := zero_lt_one.trans_le hn'
  have hA := hN.trans_le ha
  have hb : (N^θ)^(1/8:ℝ) ≤ N := by
    rw [←Real.rpow_mul hN.le]
    exact (Real.rpow_le_rpow_of_exponent_le hn'
      (by linarith only [ht] : θ*(1/8) ≤ 1)).trans_eq (Real.rpow_one _)
  have hc : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have h₃ : 3 ≤ Real.exp A := by linarith only [hc,hn,ha]
  have hi : g⁻¹ ≤ A := by rw [←one_div,div_le_iff₀ hg,mul_comm]; exact hga
  calc
    _ = 3*(N^θ)^(1/8:ℝ)*g⁻¹*Real.exp (-8*A)*E := by rw [div_eq_mul_inv];ring
    _ ≤ Real.exp A*Real.exp A*Real.exp A*Real.exp (-8*A)*E := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul h₃ (hb.trans (ha.trans hc)) (by positivity) (Real.exp_pos _).le)
          (hi.trans hc) (by positivity) (by positivity)) (by positivity)) he
    _ ≤ Real.exp (-N + -N)*E := by
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha,hn])) he
    _ ≤ W*H := by
      rw [Real.exp_add,mul_assoc]
      exact mul_le_mul hp hh (by positivity) ((Real.exp_pos _).le.trans hp)

theorem free_covariance_price {D b b' E L : ℝ} (hn : 8 ≤ N) (ha : N ≤ A)
    (ht : θ ≤ 1) (hg : 0 < g) (hga : 1 ≤ g*A)
    (he : 0 ≤ E) (hh : Real.exp (-N)*E ≤ H)
    (hp : Real.exp (-N) ≤ N^(-(L+1))) (hb : |b'-b| ≤ Real.exp (-8*A)*E) :
    3*((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*D + |b|/g)) + N^(-(L+1))*H ≤
      3*((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*D + |b'|/g)) + N^(-L)*H := by
  have hN : 0 < N := by linarith only [hn]
  have hh' : 0 ≤ H := (mul_nonneg (Real.exp_pos _).le he).trans hh
  have hE := suppress_shift hn ha ht hg hga he hh hp
  have hb₁ : |b| ≤ |b'| + Real.exp (-8*A)*E := by
    linarith only [abs_sub_abs_le_abs_sub b b',hb,abs_sub_comm b b']
  have hu : N^(-(L+1))*H + N^(-(L+1))*H ≤ N^(-L)*H := by
    rw [←two_mul,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (show 2 ≤ N by linarith only [hn]) (by positivity : 0 ≤ N^(-(L+1)))).trans_eq ?_) hh'
    calc
      _ = N^((1:ℝ)+ -(L+1)) := by rw [Real.rpow_add hN,Real.rpow_one]
      _ = _ := by congr 1;ring
  have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb₁ hg.le)
    (by positivity : 0 ≤ (N^θ)^(1/8:ℝ))
  rw [add_div] at h₁
  linarith only [hE,hu,h₁]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
