import Critical.FastThetaEdges

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaEdgeRateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

theorem compare_identity (A : ℝ) :
    (∫ u in Ioc (1:ℝ) 2, 2*A*u^(-2:ℤ)) = A := by
  have he : (0:ℝ) ∉ Set.uIcc (1:ℝ) 2 := by norm_num [Set.uIcc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by norm_num,he⟩)]
  norm_num
  ring

theorem compare_integrable (A : ℝ) :
    IntegrableOn (fun u => 2*A*u^(-2:ℤ)) (Ioc (1:ℝ) 2) := by
  have hh : ContinuousOn (fun u : ℝ => 2*A*u^(-2:ℤ)) (Icc 1 2) := by
    intro x hx
    have := (zero_lt_one.trans_le hx.1).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact Or.inl this)
  exact (hh.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

variable (J : Token)

theorem slice_rate (ht : 0 < t) (hu : t ≤ 1/8) {u : ℝ} (hh : u ∈ Ioc (1:ℝ) 2) :
    |(∑' k, 2*t^2*term J (u*t) k) - 2*target J*u^(-2:ℤ)| ≤
      4*cost J*Real.sqrt t := by
  have hp := zero_lt_one.trans hh.1
  have hm := mul_le_mul hh.2 hu ht.le (by norm_num)
  have hc := term_rate J (mul_pos hp ht) (hm.trans (by norm_num))
  have hs : Real.sqrt (u*t) ≤ 2*Real.sqrt t := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by
      rw [mul_pow,Real.sq_sqrt ht.le]
      exact mul_le_mul_of_nonneg_right (hh.2.trans (by norm_num)) ht.le⟩
  rw [tsum_mul_left,zpow_neg,zpow_ofNat,show 2*t^2*(∑' k, term J (u*t) k) -
    2*target J*(u^2)⁻¹ = 2*(((u*t)^2*(∑' k, term J (u*t) k))-target J)/u^2 by
      field_simp; ring,abs_div,abs_of_pos (sq_pos_of_pos hp),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := hc.trans (mul_le_mul_of_nonneg_left hs (cost_nonneg J))
  exact (div_le_self (by positivity) (one_le_pow₀ hh.1.le)).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

theorem interior_rate (ht : 0 < t) (hu : t ≤ 1/8) :
    |(∑' k, interior J t k) - target J| ≤ 4*cost J*Real.sqrt t := by
  have hh := close_integral (by norm_num : (1:ℝ) ≤ 2) (slice J ht).integrates
    (compare_integrable (target J)) (fun _ hv => slice_rate J ht hu hv)
  rw [compare_identity] at hh
  rw [show (∑' k, interior J t k) = _ from (slice J ht).total.tsum_eq]
  exact hh.trans_eq (by ring)

end Critical.LinearFlow.Meter.Trace
