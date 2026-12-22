import PaperAlignment.PrefixLogWeights

/-! The moment window can be chosen at logarithmic cost, without any
loss in the power of the cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.LogBound
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance logLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance logLimitProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 980000



variable {n l α : ℕ} {κ K H q x B : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

variable {N D : ℝ}

def entry (N : ℝ) := scale N^5*tiny N^256

theorem entry_nonneg (hn : 1 ≤ N) : 0 ≤ entry N := by
  have h := zero_lt_one.trans_le (scale_one hn)
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  unfold entry
  positivity

theorem entry_four : entry N ^ 4 = scale N^20*tiny N^1024 := by
  rw [entry,mul_pow,← pow_mul,← pow_mul]

theorem entry_zero : Tendsto entry atTop (𝓝 0) := by
  refine (tendsto_roughThreshold_atTop_zero 1 5).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  rw [entry,tiny_sqrt hN,scale,roughThreshold,one_mul,show -(1:ℝ)/2 = -(1/2) by ring,
    Real.rpow_neg hN.le,← Real.sqrt_eq_rpow,mul_comm]

theorem above (R : ℝ) : ∀ᶠ N in atTop, R ≤ scale N := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop R)] with N h
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem accommodates (f : ℝ) :
    ∀ᶠ N in atTop, roughThreshold f N 4 ≤ entry N/2 := by
  filter_upwards [above (2*f),eventually_ge_atTop (1:ℝ)] with N h hn
  have hd := zero_lt_one.trans_le hn
  have hp := zero_lt_one.trans_le (scale_one hn)
  have he : roughThreshold f N 4 = f*(Real.sqrt N)⁻¹*scale N^4 := by
    rw [scale,roughThreshold,show -(1:ℝ)/2 = -(1/2) by ring,
      Real.rpow_neg hd.le,← Real.sqrt_eq_rpow]
  rw [he,entry,pow_succ _ 4,tiny_sqrt hd]
  linarith only [mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (Real.sqrt N)⁻¹*scale N^4)]

end Critical.Shield.Alarm.Mass.Force.Mean.LogBound
