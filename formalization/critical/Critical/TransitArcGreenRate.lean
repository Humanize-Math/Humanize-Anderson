import Critical.TransitArcGreenEvent
import Critical.TransitArcGreenFee
import Critical.TransitArcGreenPieces
import Critical.TransitHeatQuietPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def greenVolume (A : ℝ) (i : ℕ) := 2*((i:ℝ)*(2*(A^(1+2:ℕ)+2)+1)^4)

theorem green_window_price (q : Plan β) (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {i : ℕ}, (i:ℝ) ≤ q.setup.loss.K*A →
      greenVolume A i * Real.exp (-χ*A) ≤ Real.exp (-greenRate D A*A)/2 ∧
      ∀ {c u : ℝ}, c+1 ≤ u →
      greenVolume A i * Real.exp (-u*A) ≤ Real.exp (-c*A)/2 := by
  filter_upwards [Room.rare_window q 1 hχ,Room.rare_window q 1 zero_lt_one,
    (green_rate_zero D).eventually (ge_mem_nhds (half_pos hχ)),
    eventually_ge_atTop (4/χ),eventually_ge_atTop (4:ℝ)]
    with A ha hb hd hl hn i hi
  have hp : 0 ≤ A := by linarith only [hn]
  have hExpOne : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  constructor
  · have hm : greenVolume A i * Real.exp (-χ*A) ≤ Real.exp (-(3*χ/4)*A) := by
      simpa only [greenVolume,mul_assoc] using ha hi
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul hm hExpOne (by norm_num) (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(div_le_iff₀ hχ).mp hl,mul_le_mul_of_nonneg_right hd hp])
  intro c u hu
  have hm : greenVolume A i * Real.exp (-(1:ℝ)*A) ≤ Real.exp (-(3*1/4)*A) := by
    simpa only [greenVolume,mul_assoc] using hb hi
  have ht : Real.exp (-u*A) ≤ Real.exp (-(1:ℝ)*A)*Real.exp (-c*A) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hu hp])
  have hg : 0 ≤ greenVolume A i := by unfold greenVolume; positivity
  refine (mul_le_mul_of_nonneg_left ht hg).trans ?_
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left hExpOne (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hn])

end Board
end Gauge
end Critical.Shield.Method.Vary
