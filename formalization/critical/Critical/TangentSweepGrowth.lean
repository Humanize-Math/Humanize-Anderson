import Critical.TangentSweepSensor
import Critical.TangentDuoCrudePower

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot


open Slice
namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "ht₀" => stamp_pos s i


structure SweepRate (s : Gauge W φ m B A) (K : ℝ) : Prop where
  large : 2 ≤ A
  budget : 4/β^2 ≤ A
  cap : (sweepCost s K)^2 ≤ A^4
  single : (2*sweepCost s 1)^2 ≤ A^4
  response : responseGain m ≤ A
  updates : ∀ k ≤ s.grid.k, (k:ℝ)*q.setup.M ≤ A^2
  step : ∀ k ≤ s.grid.k, crudePriceStep m k ≤ A^2

theorem sweep_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, 0 ≤ K → SweepRate s K := by
  let L := q.setup.loss.K
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4/β^2),
    eventually_ge_atTop (scaleCost q K * (L+1)),eventually_ge_atTop (2*scaleCost q 1*(L+1)),
    eventually_ge_atTop (responseGain m),eventually_ge_atTop (L*q.setup.M),
    eventually_ge_atTop (crudeDepth m)] with A ha hb hc hd he hf hg s hK
  have ha' : 1 ≤ A := by linarith only [ha]
  have hl : (s.grid.k:ℝ)+1 ≤ (L+1)*A := by
    rw [add_mul,one_mul]
    exact add_le_add s.grid.count ha'
  have hu := scaleCost_pos q zero_le_one
  have hv := scaleCost_pos q hK
  refine ⟨ha,hb,?_,?_,he,?_,fun _ hk => crude_step_sq hk ha' hg⟩
  · rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    refine pow_le_pow_left₀ (sweepCost_nonneg _ hK) ?_ 2
    exact (mul_le_mul_of_nonneg_left hl hv).trans (by rw [←mul_assoc,sq]; gcongr)
  · rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by norm_num) (sweepCost_nonneg _ zero_le_one)) ?_ 2
    rw [sweepCost,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*scaleCost q 1)).trans
      (by rw [←mul_assoc,sq]; gcongr)
  intro k hk
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans s.grid.count) q.setup.nonneg).trans ?_
  rw [mul_right_comm,sq]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

theorem sweep_multiply {D F G I Z a b : ℝ} {n : ℕ}
    (ha : 2 ≤ A) (ha' : 0 ≤ a) (hb : 0 ≤ b)
    (_hd : 0 ≤ D) (hf : 0 ≤ F) (hg : 0 ≤ G) (hz : 0 ≤ Z)
    (hd' : D ≤ A) (hf' : F ≤ A^2) (hg' : G ≤ A^2) (hi : I ≤ A) (hi' : 0 ≤ I)
    (hz' : Z ≤ A^4) {Y : ℝ} (hy : Y ≤ A^4) :
    Y*a + D*(F*(G^n*(I*(b+Z*a)))) ≤ A^(2*n+9)*(b+a) := by
  have ha₀ : 0 < A := by linarith
  have hv : 1 ≤ A := by linarith
  have ht := one_le_pow₀ (n:=4) hv
  have he : b+Z*a ≤ A^4*(b+a) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hb ht) (mul_le_mul_of_nonneg_right hz' ha')
  have hu : Y*a ≤ A^(2*n+8)*(b+a) := mul_le_mul
    (hy.trans (pow_le_pow_right₀ hv (by omega))) (le_add_of_nonneg_left hb) ha' (by positivity)
  have hh : D*(F*(G^n*(I*(b+Z*a)))) ≤ A^(2*n+8)*(b+a) := by
    refine le_trans (mul_le_mul hd' (mul_le_mul hf' (mul_le_mul
      (pow_le_pow_left₀ hg hg' n) (mul_le_mul hi he (by positivity) ha₀.le)
      (by positivity) (by positivity)) (by positivity) (by positivity))
      (by positivity) ha₀.le) ?_
    exact le_of_eq (by rw [pow_add,pow_mul]; ring)
  refine (add_le_add hu hh).trans ?_
  rw [← two_mul,show 2*n+9=2*n+8+1 by omega,pow_succ' A (2*n+8),mul_assoc A]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
