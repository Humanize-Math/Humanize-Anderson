import PaperAlignment.WaveCancelVariance
import PaperAlignment.CommonPowerRate

/-! Explicit powers at the dyadic cutoff. A time-independent matrix
distance K/N suffices even after polynomial losses in the logarithm. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelRateTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


theorem cancel_price :
    ∀ᶠ N : ℝ in atTop, Arc.Scale.price N 4 ^ 2 ≤ 5*N^(-(7/8:ℝ)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(log_cost 8 (show (0:ℝ) < 1/8 by norm_num)).eventually
    (ge_mem_nhds zero_lt_one)] with N hN h
  have hn := zero_lt_one.trans_le hN
  have hg : (1+Real.log N)^8 ≤ N^(1/8:ℝ) := by
    rw [Real.rpow_neg hn.le,←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at h
    exact h
  have hh : (1:ℝ) ≤ N^(1/8:ℝ) := Real.one_le_rpow hN (by norm_num)
  rw [Arc.Scale.price_sq hN,scalar,show -(7/8:ℝ)=1/8 + (-1) by norm_num,
    Real.rpow_add hn,Real.rpow_neg_one,←div_eq_mul_inv]
  push_cast
  field_simp
  apply div_le_div_of_nonneg_right _ hn.le
  linarith only [hg,hh]

def cancelFactor (β K C D A U : ℝ) :=
  (8*(cancelCost β*K*C*D^2*5)^2)^(14/15:ℝ) * A^(1-(14/15:ℝ)) * U

theorem cancelFactor_nonneg {A U : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) :
    0 ≤ cancelFactor β K C D A U := by
  unfold cancelFactor
  positivity

theorem cancel_power {A U : ℝ} (hβ : 0 < β) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hn : 0 < N)
    (hp : Arc.Scale.price N 4 ^ 2 ≤ 5*N^(-(7/8:ℝ))) :
    (8*(cancelCost β*(K/N)*C*(D*Arc.Scale.price N 4)^2)^2)^(14/15:ℝ) *
      A^(1-(14/15:ℝ))*U ≤ cancelFactor β K C D A U*N^(-(7/2:ℝ)) := by
  have hc := cancelCost_pos hβ
  let V := cancelCost β*K*C*D^2*5
  have h₁ : cancelCost β*(K/N)*C*(D*Arc.Scale.price N 4)^2 ≤
      V*N^(-(15/8:ℝ)) := by
    rw [mul_pow D]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
      (by positivity : 0 ≤ cancelCost β*(K/N)*C)).trans_eq ?_
    unfold V
    rw [show -(15/8:ℝ)= -(7/8:ℝ) + (-1) by norm_num,Real.rpow_add hn,Real.rpow_neg_one]
    ring
  have h₂ : 8*(cancelCost β*(K/N)*C*(D*Arc.Scale.price N 4)^2)^2 ≤
      (8*V^2)*N^(-(15/4:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
      (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
    rw [mul_pow V,sq (N^(-(15/8:ℝ))),←Real.rpow_add hn,
      show -(15/8:ℝ) + -(15/8:ℝ) = -(15/4:ℝ) by norm_num,mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 14/15))
    (Real.rpow_nonneg hA (1-(14/15:ℝ)))) hU).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ 8*V^2) (by positivity),←Real.rpow_mul hn.le,
    show -(15/4:ℝ)*(14/15) = -(7/2:ℝ) by norm_num]
  unfold V cancelFactor
  ring

end Critical.Shield.Reset.Comparison
end
