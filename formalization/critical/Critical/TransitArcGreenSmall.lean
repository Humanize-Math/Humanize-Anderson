import Critical.SpatialRestartFourthRate
import Critical.TransitArcGreenRate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem green_half_price (D : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ}, Fit N A θ →
      Real.exp (-(2*N^(1/8:ℝ))) ≤ Real.exp (-greenRate D A*A)/8 := by
  let L : ℝ := 128*((D+36:ℕ):ℝ)
  filter_upwards [Spatial.Quartic.log_cost (by norm_num : (0:ℝ) < 1/8)
    L (8+L*Real.log 2)] with N h A θ ht
  have hn := zero_lt_one.trans ht.positive
  have ha := hn.trans_le ht.low
  have hl := Real.log_le_log ha ht.high
  rw [Real.log_mul (by norm_num) hn.ne'] at hl
  have ht' : greenRate D A*A = 1+L*Real.log A := div_mul_cancel₀ _ ha.ne'
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  refine (mul_le_mul_of_nonneg_left (show 8 ≤ Real.exp 7 by
    linarith only [Real.add_one_le_exp 7]) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp,neg_mul,ht']
  linarith only [h,mul_le_mul_of_nonneg_left hl (by unfold L; positivity : 0 ≤ L),
    (by positivity : 0 ≤ N^(1/8:ℝ))]

theorem green_refresh_price (q : Plan β) (hχ : 0 < χ) (D n : ℕ) :
    ∀ᶠ A in atTop, ∀ {i : ℕ}, (i:ℝ) ≤ q.setup.loss.K*A →
      ∀ {c u : ℝ}, c+1 ≤ u → ∀ {r : ℝ}, 0 ≤ r →
      i*((2*(A^(n+2)+2)+1)^4*(Real.exp (-χ*A)*r + Real.exp (-u*A))) ≤
        Real.exp (-greenRate D A*A)/16*r + Real.exp (-c*A)/16 := by
  filter_upwards [Room.rare_window q n hχ,Room.rare_window q n zero_lt_one,
    (green_rate_zero D).eventually (ge_mem_nhds (half_pos hχ)),
    eventually_ge_atTop (28/χ),eventually_ge_atTop (12:ℝ)]
    with A ha hb hd hl hn i hi c u hu r hr
  have hp : 0 < A := by linarith only [hn]
  have h8 : (8:ℝ) ≤ Real.exp 7 := by linarith only [Real.add_one_le_exp 7]
  let V := (2*(A^(n+2)+2)+1)^4
  have h₁ : i*(V*Real.exp (-χ*A)) ≤ Real.exp (-greenRate D A*A)/16 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
    refine (le_of_eq ?_).trans ((mul_le_mul (ha hi) h8 (by norm_num) (Real.exp_pos _).le).trans ?_)
    · unfold V
      ring
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [(div_le_iff₀ hχ).mp hl,mul_le_mul_of_nonneg_right hd hp.le]
  have h₂ : i*(V*Real.exp (-u*A)) ≤ Real.exp (-c*A)/16 := by
    have hh : Real.exp (-u*A) ≤ Real.exp (-(1:ℝ)*A)*Real.exp (-c*A) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hu hp.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (by unfold V; positivity)) (Nat.cast_nonneg i)).trans ?_
    rw [←mul_assoc V,←mul_assoc (i:ℝ),le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul (hb hi) h8 (by norm_num) (Real.exp_pos _).le)
      (Real.exp_pos (-c*A)).le).trans ?_)
    · unfold V
      ring
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [hn]
  change i*(V*_) ≤ _
  rw [mul_add,mul_add,←mul_assoc V,←mul_assoc (i:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ hr) h₂

end Board
end Gauge
end Critical.Shield.Method.Vary
