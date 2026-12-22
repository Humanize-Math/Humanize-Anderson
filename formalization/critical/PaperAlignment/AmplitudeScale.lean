import PaperAlignment.AmplitudeEstimate
import PaperAlignment.AmplitudeSolve
import PaperAlignment.DecayBoard

/-! No small-radius hypothesis is needed beyond the plate and
a uniform lower bound on the strip index. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)

open TwoLoop.Return.Difference
namespace Gauge.Board
variable (b₀ : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "V₀" => Tangent.Match.Velocity MatrixData

include b₀ in
theorem small_mixed (hN : 10000*Amplitude.mixedCost ≤ N) (hp : w ∈ Plate β J A) :
    (rad endIndex)^2 ≤ 1 ∧
    (rad endIndex)^2 * Amplitude.mixedCost ≤ w.2.1.2.1 := by
  let H := b₀.room.self_of_nhds
  have he : H.data.g = w.2.1.2.1 := (values H.pos w.2.1 H.inside).2.1
  have hg := H.data.g_positive
  have hu := (H.plate_strength hp b₀.fit).1
  have ha := b₀.fit.positive.trans_le b₀.fit.low
  have hv : 1 ≤ A*H.data.g := by
    by_cases h : H.data.g ≤ 1
    · exact hu.trans (mul_le_mul_of_nonneg_left (by nlinarith only [h,hg]) s.pos.le)
    exact one_le_mul_of_one_le_of_one_le ha.le (le_of_not_ge h)
  have hc := Amplitude.mixedCost_pos
  have ht := hN.trans b₀.fit.low
  have he₁ : A/100 ≤ Real.exp (A/100) := by linarith only [Real.add_one_le_exp (A/100)]
  have he₂ : 100*Amplitude.mixedCost ≤ Real.exp (A/100) := by linarith only [he₁,ht]
  have hw := mul_le_mul he₁ he₂ (by positivity) (Real.exp_pos _).le
  have h₀ : A*Amplitude.mixedCost ≤ (Real.exp (A/100))^2 := by linarith only [hw]
  rw [Tangent.Radii.radius,if_neg (lt_irrefl _),neg_div,Real.exp_neg,inv_pow,← he]
  constructor
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith only [ha])))
  rw [inv_mul_le_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hv hc.le
  have h₂ := mul_le_mul_of_nonneg_right h₀ hg.le
  linarith only [h₁,h₂]

end Gauge.Board
end Critical.Shield.Method.Vary
