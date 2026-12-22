import Critical.TransitFineWall

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineCycleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Slice

namespace Room
variable (h : s.Room w) {i : ℕ} (hi : i < s.grid.k) (z : ℕ → Ω) (v : Input)
    (V : ℕ → UnitTorusOperator)
local notation "η₀" => heatReserve m
local notation "t₀" => s.grid.t (j+1)
local notation "D₀" => Slice.multiplier m K
local notation "Q₀" => Board.sensorCost q K

def initialBill (K : ℝ) :=
  compressionCost K β A (η₀) ‖V i‖ v + (scaleCost q K)^2 * h.inputSize hi z v (V i)

theorem initialBill_pos (K : ℝ) : 0 ≤ h.initialBill hi z v V K := by
  refine add_nonneg ?_ (mul_nonneg (sq_nonneg _) (h.inputSize_nonneg hi z v (V i)))
  unfold compressionCost
  positivity

theorem frozen_bill (hj : j < s.grid.k) (hp : Wall s K) (hl : i ≤ j) (x : UnitTorus) :
    ‖h.vectorRate j z v (V i) x‖ ≤ 16^(j-i)*h.initialBill hi z v V K := by
  have hc : 0 ≤ compressionCost K β A (η₀) ‖V i‖ v := by
    unfold compressionCost
    positivity
  have hu : ‖h.sensorInserted hj z v (V i) x‖ ≤
      (scaleCost q K*4^(j-i))^2 * h.inputSize hi z v (V i) := by
    rw [pi_norm_le_iff_of_nonempty]
    intro a
    rw [Real.norm_eq_abs]
    exact h.frozen_response hj hi z v (V i) hp.size hp.high hp.leak hl (hp.heated h hl hj z x a)
  refine (show ‖h.vectorRate j z v (V i) x‖ ≤
      ‖h.vectorRate j z v (V i) x - h.sensorInserted hj z v (V i) x‖ +
      ‖h.sensorInserted hj z v (V i) x‖ from by
    simpa only [sub_add_cancel] using norm_add_le
      (h.vectorRate j z v (V i) x - h.sensorInserted hj z v (V i) x)
      (h.sensorInserted hj z v (V i) x)).trans ?_
  refine (add_le_add (hp.compression h hj z v (V i) x) hu).trans ?_
  unfold initialBill
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num))) ?_
  exact le_of_eq (by rw [mul_pow,←pow_mul,mul_comm (j-i) 2,pow_mul];ring)

theorem sensor_bill (hj : j < s.grid.k) (hp : Wall s K) (hl : i ≤ j)
    (hu : h.Follows z v V i j) (x : UnitTorus) :
    ‖h.vectorRate j z v (V j) x‖ ≤
      (1+Q₀)*(D₀^(j-i)*h.initialBill hi z v V K) := by
  refine h.update_iterate z v V hl hj hp.probes (h.initialBill_pos hi z v V K) ?_ hu x
  intro l hv y
  obtain ⟨hl,hu'⟩ := Finset.mem_Icc.mp hv
  exact h.frozen_bill hi z v V (hu'.trans_lt hj) hp hl y

end Room


end Gauge
end Critical.Shield.Method.Vary
