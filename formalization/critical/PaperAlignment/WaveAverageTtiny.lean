import PaperAlignment.WaveAverageQtransfer

/-! Polynomial estimates for every dyadic cutoff at the recorded
radius R = exp(-2βN), N = 2^k. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Waves Waves.Kernel

variable {β : ℝ} (hb : 0 < β)

include hb

theorem wave_time_cost (C : ℝ) (m : ℕ) :
    ∀ᶠ k in atTop, C * time (2*β*scale k) * scale k ^ m ≤ 1 := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ)
    (4*β) (by positivity)).comp scale_tendsto).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with k hk
  simp only [Function.comp_apply,Real.rpow_natCast] at hk
  refine le_trans (le_of_eq ?_) (le_of_lt hk)
  rw [time,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem wave_fixed_cost (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ k in atTop, ∀ p ∈ directions,
      time (2*β*scale k) * (3/2*frequency p) ≤ 1/8 ∧
      Real.sqrt (Reference.fixedPrice p ^ 2 * time (2*β*scale k)^2 * B) ≤ 1/scale k^2 := by
  refine (eventually_all_finset _).mpr ?_
  intro p _
  filter_upwards [wave_time_cost hb (12*frequency p) 0,
    wave_time_cost hb (Real.sqrt (Reference.fixedPrice p ^2*B)) 2] with k hl hr
  have hk : 0 < scale k := by unfold scale;positivity
  rw [pow_zero,mul_one] at hl
  refine ⟨by linarith only [hl],?_⟩
  rw [le_div_iff₀ (by positivity),mul_right_comm _ _ B,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (time_pos _).le]
  exact hr

theorem wave_box_cost (B C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k in atTop,
      time (2*β*scale k)*energyBox (2^k) ≤ 1/8 ∧
      416*Real.pi^2*scale k^2*time (2*β*scale k)*B ≤ 1/scale k^3 ∧
      C*time (2*β*scale k)^2*4^4 ≤ 1/scale k^6 := by
  filter_upwards [wave_time_cost hb (8*6*(2*Real.pi)^2) 2,
    wave_time_cost hb (416*Real.pi^2*B) 5, wave_time_cost hb (C*4^4) 6] with k hl hm hr
  have hk : 0 < scale k := by unfold scale;positivity
  have he : time (2*β*scale k) ≤ 1 := by
    unfold time
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hb hk]))
  refine ⟨?_,?_,?_⟩
  · rw [energyBox,show ((2^k:ℕ):ℝ) = scale k by simp [scale]]
    linarith only [hl]
  · rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hm
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hr
    have hh := time_pos (2*β*scale k)
    have h := mul_le_mul_of_nonneg_left (show time (2*β*scale k)^2 ≤ time (2*β*scale k) by rw [sq]; exact mul_le_of_le_one_right hh.le he)
      (show 0 ≤ C*4^4*scale k^6 by positivity)
    linarith only [h]

end Critical.Shield.Reset.Comparison
end
