import Critical.TransitBalanceLast
import Critical.AlarmFluxBrief

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}



variable {ρ a : ℝ}

theorem log_cost (p : ℕ) (ha : ρ < a) :
    Tendsto (fun n : ℝ => n^ρ*((1+Real.log n)^p/n^a)) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (p:ℝ) (sub_pos.mpr ha)).tendsto_div_nhds_zero.const_mul
    ((2:ℝ)^p)
  simp only [Real.rpow_natCast,mul_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn
    have := Real.log_nonneg hn
    have := zero_lt_one.trans_le hn
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn hl
  have he := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ 1 + Real.log n)
    (by linarith only [hl] : 1+Real.log n ≤ 2*Real.log n) p
  rw [mul_pow] at he
  rw [Real.rpow_sub hn,div_div_eq_mul_div,← mul_div_assoc,← mul_div_assoc]
  have hu := mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos hn ρ).le
  exact div_le_div_of_nonneg_right (by linarith only [hu]) (Real.rpow_pos_of_pos hn _).le

theorem bill_cost (hρ : ρ < 1/2) :
    Tendsto (fun n : ℝ => n^ρ*billJ n) atTop (𝓝 0) := by
  have hh := (log_cost 8 hρ).add (log_cost 0 hρ)
  rw [zero_add] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  simp only [billJ,amount,Increment.small,one_div,Real.sqrt_eq_rpow,Nat.cast_one,pow_zero]
  rw [Real.one_rpow]
  ring

theorem exp_cost {d : ℝ} (hd : 0 < d) (ρ : ℝ) :
    Tendsto (fun n : ℝ => n^ρ*Real.exp (-(d*n))) atTop (𝓝 0) := by
  simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ρ d hd

theorem short_cost (q : Seed.Plan β) (C : ℝ) (hρ : ρ < 1/2) :
    Tendsto (fun n : ℝ => n^ρ*(Suffix.allowance 20 (stride q.setup) *
        (1+Real.log n)*shortPrice q C n)) atTop (𝓝 0) := by
  have hl := (log_cost 9 hρ).add (log_cost 1 hρ)
  have hh := log_cost 1 (lt_trans hρ (by norm_num : (1:ℝ)/2 < 1))
  let M := (2/(10*q.setup.δ))^2 / (4*(β/3))
  have hr := ((hl.const_mul C).add (hh.const_mul M)).const_mul (Suffix.allowance 20 (stride q.setup))
  simp only [mul_zero,add_zero] at hr
  refine hr.congr' (.of_forall fun n => ?_)
  simp only [M,shortPrice,billJ,amount,Increment.small,one_div,Real.sqrt_eq_rpow,
    Nat.cast_one,Real.one_rpow,pow_one,Real.rpow_one]
  rw [div_mul_eq_div_div]
  ring

def sideCost (q : Seed.Plan β) (L B A d C κ n : ℝ) :=
  endCharge q.setup κ * Real.exp (-(β/4)*n) +
  (A*n*Real.exp (-(d*n)) + C*billJ n + (4*(1+startFee L B)/β) / Real.sqrt n) /
    (β/6)^(1/4:ℝ)

theorem side_cost (q : Seed.Plan β) (L B A C κ : ℝ) (hρ : ρ < 1/2)
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => n^ρ * sideCost q L B A d C κ n) atTop (𝓝 0) := by
  have he := (exp_cost (div_pos q.beta (by norm_num : (0:ℝ) < 4)) ρ).const_mul
    (endCharge q.setup κ)
  have hg := (exp_cost hd (ρ+1)).const_mul A
  have hh := (bill_cost hρ).const_mul C
  have hu := (log_cost 0 hρ).const_mul (4*(1+startFee L B)/β)
  have hs := he.add (((hg.add hh).add hu).div_const ((β/6)^(1/4:ℝ)))
  simp only [mul_zero,add_zero,zero_div] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  rw [sideCost,Real.rpow_add_one hn.ne',pow_zero,Real.sqrt_eq_rpow]
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

