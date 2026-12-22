import Critical.TransitArcOriginColumns
import Critical.TransitArcMeanRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



open TwoLoop TwoLoop.Return TwoLoop.Return.Difference
local notation "I" => Grid 4

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "Bloc" => Tangent.Match.Velocity MatrixData

variable {F : Bloc →ₗ[ℝ] MatrixData}

theorem OriginColumns.read (h : OriginColumns F g N) (t : ℝ) (v : State) :
    ‖F (readingVelocity t g v) - v.2.2‖ ≤
      |t^2*v.1| * (1/50 / root N^4) + |2*v.2.1| * (1/50) + (1/50 / root N^4)*‖v.2.2‖ := by
  have he : readingVelocity t g v =
      (t^2*v.1) • ((0,1,0,0) : Bloc) + (2*v.2.1) • ((0,0,g,0) : Bloc) +
      (0,0,0,v.2.2) := by
    simp [readingVelocity,mul_right_comm]
  rw [he,map_add,map_add,map_smul,map_smul,add_sub_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.matrix _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left h.mass (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h.noise (abs_nonneg _))

private theorem price {x μ k d σ : ℝ} (hx : 1 ≤ x) (hj : 0 ≤ J) (hs : 0 ≤ σ)
    (hm : μ ≤ J*σ) (hk : k ≤ 1600*σ/x^50) (hd : d ≤ σ) :
    μ*(1/50/x^4) + k*(1/50) + (1/50/x^4)*d ≤ (J+40)*σ/x^4 := by
  have hp := zero_lt_one.trans_le hx
  have h₁ := (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1600*σ)
    (by positivity : 0 < x^4) (pow_le_pow_right₀ hx (by decide : 4 ≤ 50)))
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1/50/x^4))
    (mul_le_mul_of_nonneg_right (hk.trans h₁) (by norm_num : (0:ℝ) ≤ 1/50)))
    (mul_le_mul_of_nonneg_left hd (by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (show J*σ/50+1600*σ/50+σ/50 ≤ (J+40)*σ by
      linarith only [hs,mul_nonneg hj hs]) (pow_nonneg hp.le 4))
  ring

theorem OriginColumns.estimate (h : OriginColumns F g N) {t σ : ℝ} {v : State}
    (hn : 1 ≤ N) (hj : 0 ≤ J) (hs : 0 ≤ σ)
    (hm : |t^2*v.1| ≤ J*σ)
    (hl : |v.2.1| ≤ 800*σ/Real.sqrt N) (hd : ‖v.2.2‖ ≤ σ) :
    ‖F (readingVelocity t g v) - v.2.2‖ ≤ (J+40)*σ/root N^4 := by
  have hx : 1 ≤ root N := Real.one_le_rpow hn (by norm_num)
  refine (h.read t v).trans (price hx hj hs hm ?_ hd)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),fifty (zero_lt_one.trans_le hn)]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Gauge
end Critical.Shield.Method.Vary
