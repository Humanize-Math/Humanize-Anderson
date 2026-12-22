import PaperAlignment.PowerCrudeFreeScale
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The exponentially localized current input budget evaluated at
the cutoff in cell units. -/
def cutoffPrice (N M C c K₁ H E : ℝ) :=
  C*N^C*Real.exp (-c*(M*Real.log N))*H + Real.exp (-K₁*N)*E

theorem cutoff_power (L C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {K₁ H E : ℝ}, 2 ≤ K₁ → 0 ≤ E →
    Real.exp (-N)*E ≤ H →
    2*cutoffPrice N M C c K₁ H E ≤ N^(-80:ℝ)*(N^(-L)*H) := by
  filter_upwards [eventually_ge_atTop ((L+82+C)/c)] with M hM
  filter_upwards [power_scale (L+81),eventually_ge_atTop C,eventually_ge_atTop (4:ℝ)]
    with N hp hNC hn
  intro K₁ H E hk he hu
  have hn' : 1 ≤ N := by linarith only [hn]
  have hpos := zero_lt_one.trans_le hn'
  have hh : 0 ≤ H := (mul_nonneg (Real.exp_pos _).le he).trans hu
  have h₁ : C*N^C*Real.exp (-c*(M*Real.log N)) ≤ N^(-(L+81)) := by
    have hex : Real.exp (-c*(M*Real.log N)) = N^(-c*M) := by
      rw [Real.rpow_def_of_pos hpos]
      congr 1
      ring
    rw [hex]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNC (by positivity)) (by positivity)) ?_
    have heq : N*N^C = N^((1:ℝ)+C) := by rw [Real.rpow_add hpos,Real.rpow_one]
    rw [heq,←Real.rpow_add hpos]
    exact Real.rpow_le_rpow_of_exponent_le hn'
      (by linarith only [(div_le_iff₀ hc).mp hM])
  have h₂ : Real.exp (-K₁*N)*E ≤ N^(-(L+81))*H := by
    calc
      _ ≤ Real.exp (-N + -N)*E := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hk hpos.le])) he
      _ = Real.exp (-N)*(Real.exp (-N)*E) := by rw [Real.exp_add,mul_assoc]
      _ ≤ _ := mul_le_mul (hp le_rfl) hu (by positivity) (by positivity)
  have heq : N^(-80:ℝ)*N^(-L) = N*N^(-(L+81)) := by
    calc
      _ = N^((1:ℝ) + -(L+81)) := by rw [←Real.rpow_add hpos]; congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hpos,Real.rpow_one]
  unfold cutoffPrice
  rw [←mul_assoc (N^(-80:ℝ)),heq,mul_assoc N]
  exact le_trans (b:=4*(N^(-(L+81))*H))
    (by linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hh])
    (mul_le_mul_of_nonneg_right hn (by positivity))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
