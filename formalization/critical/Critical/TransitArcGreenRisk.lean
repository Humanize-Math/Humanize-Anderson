import Critical.TransitArcGreenSmall
import Critical.TransitArcGreenLocalized
import Critical.SpatialRestartGreenLive
import Critical.AnnulusEvenExcess
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenEarlyTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem early_risk (D : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ}, Fit N A θ →
      greenRisk N A ≤ Real.exp (-256*(((D+32:ℕ):ℝ)*Real.log A)) := by
  let L := 2*D+28
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((green_rate_zero L).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)))
  filter_upwards [green_half_price L,eventually_ge_atTop A₀] with N hn hl A θ hf
  have ha := (zero_lt_one.trans hf.positive).trans_le hf.low
  have h₁ := hn hf
  have h₂ : Real.exp (-(3*(1/50)/4)*A) ≤ Real.exp (-greenRate L A*A) := by
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (h₀' A (hl.trans hf.low)) ha.le,ha]
  have h₃ : greenRate L A*A = 1+128*((L+36:ℕ):ℝ)*Real.log A := div_mul_cancel₀ _ ha.ne'
  have he : Real.exp (-256*(((D+32:ℕ):ℝ)*Real.log A)) =
      Real.exp (-greenRate L A*A)*Real.exp 1 := by
    rw [← Real.exp_add,neg_mul (greenRate L A),h₃]
    unfold L
    push_cast
    congr 1
    ring
  rw [he,greenRisk]
  have hh : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  linarith only [h₁,h₂,Real.exp_pos (-greenRate L A*A),
    mul_le_mul_of_nonneg_left hh (Real.exp_pos (-greenRate L A*A)).le]

theorem early_shorten {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Z → ℂ} {E : Set Z} {D : ℕ}
    (hn : 2 ≤ N) (ha : N ≤ A) (hh : 0 ≤ H)
    (hf : Bound μ 256 f (A^D*H))
    (hr : μ.real E ≤ Real.exp (-256*(((D+32:ℕ):ℝ)*Real.log A))) :
    Bound (μ.restrict E) 128 f (N^(-1/5:ℝ)*H/2) := by
  have hp : 0 < A := by linarith only [hn,ha]
  refine (hf.short E hr).mono (le_trans (le_of_eq ?_) (green_piece_price hn ha hh))
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp,pow_add]
  field_simp
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
