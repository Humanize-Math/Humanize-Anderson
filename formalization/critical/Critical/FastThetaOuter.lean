import Critical.FastThetaEdges

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaOuterOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

theorem link_slope (ht : 0 < t) :
    0 ≤ cutoffGreenSymbol t 1/t ∧ cutoffGreenSymbol t 1/t ≤ 1 ∧
      |cutoffGreenSymbol t 1/t - 1| ≤ t := by
  have hh : freeHeatSymbol t 1 ≤ cutoffGreenSymbol t 1/t := by
    rw [cutoffGreenSymbol,le_div_iff₀ ht,div_one,freeHeatSymbol,neg_mul,
      Real.exp_neg,le_sub_iff_add_le]
    field_simp
    exact (div_le_one (Real.exp_pos _)).mpr (Real.add_one_le_exp _)
  have hu := (div_le_one ht).mpr (cutoffGreenSymbol_le_time zero_lt_one)
  refine ⟨le_trans (Real.exp_pos _).le hh,hu,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  unfold freeHeatSymbol at hh
  rw [mul_one] at hh
  linarith only [Real.add_one_le_exp (-t),hh]

variable (J : Token)

theorem exterior_rate (ht : 0 < t) (hu : t ≤ 1/8) :
    |(∑' k, exterior J t k) - 2*target J| ≤
      2*(cost J + |target J|)*Real.sqrt t := by
  have h₁ : t ≤ 1 := hu.trans (by norm_num)
  have he := term_rate J ht (hu.trans (by norm_num))
  obtain ⟨hp,hh,hl⟩ := link_slope ht
  have hm := mul_le_mul_of_nonneg_right he hp
  have hh' := mul_le_of_le_one_right (mul_nonneg (cost_nonneg J) (Real.sqrt_nonneg t)) hh
  have h₂ : t ≤ Real.sqrt t :=
    (Real.le_sqrt ht.le ht.le).mpr (pow_le_of_le_one ht.le h₁ (by decide))
  have hr := mul_le_mul_of_nonneg_left (hl.trans h₂) (abs_nonneg (target J))
  rw [← abs_mul] at hr
  rw [←abs_of_nonneg hp,← abs_mul] at hm
  unfold exterior
  rw [tsum_mul_left,show 2*t*cutoffGreenSymbol t 1*(∑' k, term J t k)-2*target J =
    2*((t^2*(∑' k, term J t k)-target J)*(cutoffGreenSymbol t 1/t) +
      target J*(cutoffGreenSymbol t 1/t - 1)) by field_simp; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_of_nonneg hp] at hm
  have hg := hm.trans hh'
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hg hr)) (by norm_num :
    (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end Critical.LinearFlow.Meter.Trace
