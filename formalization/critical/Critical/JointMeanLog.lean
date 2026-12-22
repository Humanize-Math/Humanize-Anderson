import Critical.JointMeanSchur

/-! Absorb the logarithmic weights uniformly above the rough threshold. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point

private theorem scale_identity {N : ℝ} (hN : 0 < N) (A B : ℝ) :
    (A*Real.log N)^16*(B*((2*Real.pi)/Real.sqrt N)^(567/512:ℝ)) =
    (A^16*B*(2*Real.pi)^(567/512:ℝ) * ((Real.log N)^16/N^(55/1024:ℝ))) *
      N^(-1/2:ℝ) := by
  have he : N^(-1/2:ℝ) / N^(55/1024:ℝ) =
      1 / (Real.sqrt N)^(567/512:ℝ) := by
    rw [← Real.rpow_sub hN,one_div,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le,
      ← Real.rpow_neg hN.le]
    norm_num
  rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _),mul_pow]
  calc
    _ = A^16*B*(2*Real.pi)^(567/512:ℝ) * (Real.log N)^16 *
        (1 / (Real.sqrt N)^(567/512:ℝ)) := by ring
    _ = _ := by rw [← he]; ring

theorem eventual_weight {f B D : ℝ} (hf : 0 < f) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {g z d : ℝ}, 0 ≤ g → g ≤ (2*Real.pi)/Real.sqrt N →
      roughThreshold f N 4 ≤ z → z ≤ 1 → 0 ≤ d → d ≤ D*(1+|Real.log z|) →
      (1+d)^16 * (B*g^(567/512:ℝ)) ≤ z/4 := by
  let A := 1+20+|Real.log f|+1/2
  let E := 1+2*D*A
  let K := E^16*B*(2*Real.pi)^(567/512:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have h : Tendsto (fun N => K*((Real.log N)^16/N^(55/1024:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((16:ℕ):ℝ)
        (by norm_num : (0:ℝ) < 55/1024)).tendsto_div_nhds_zero.const_mul K)
  filter_upwards [h.eventually_le_const (by positivity : 0 < f/4),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with N hN hn hl
  intro g z d hg h₁ hz hz' hd hs
  have hp := zero_lt_one.trans_le hl
  have hq : (1:ℝ)*N^(-(20:ℝ)) ≤ 1 := by
    rw [one_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  have hlog : 1+|Real.log z| ≤ A*(1+Real.log N) := by
    simpa only [A,Real.log_one,abs_zero,add_zero] using
      nonlinear_schedule_logBudget_le hl zero_lt_one hf hq
        (show (1:ℝ) ≤ 1 from le_rfl) (by decide : 1 ≤ (4:ℕ)) hz hz'
  have he : 1 + d ≤ E*Real.log N := by
    have hh := hs.trans (mul_le_mul_of_nonneg_left (hlog.trans
      (mul_le_mul_of_nonneg_left (show 1 + Real.log N ≤ 2*Real.log N by linarith) hA)) hD)
    unfold E
    linarith only [hn,hh]
  have h₀ : f*N^(-1/2:ℝ) ≤ z := (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (n := 4) (le_add_of_nonneg_right (Real.log_nonneg hl)))).trans hz
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) he 16)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg h₁ (by norm_num)) hB)
    (by positivity) (by positivity)).trans ?_
  rw [scale_identity hp]
  exact (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hp.le (-1/2))).trans
    (by linarith only [h₀])

end Point
end Critical.Shield.Alarm

