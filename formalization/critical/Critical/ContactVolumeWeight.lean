import Critical.ContactBridgePrice

/-! A small interpolation loss suffices to add the quadratic
distance weight in the mean estimate. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter Topology ShortTest.ShortAt EndpointKernel
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {g w U A z : ℝ}

theorem weight_decay (hw : 0 < w) (x y : UnitTorus) :
    meanWeight (w^2) (y-x) * decay w 16 x y ≤ 1 := by
  rw [meanWeight,show dist (y-x) 0 = dist y x by simpa only [sub_self] using dist_sub_right y x x,decay,mul_one_div,div_le_iff₀ (by positivity),one_mul,
    ← div_pow]
  have h : 0 ≤ dist y x / w := by positivity
  exact (show 1+(dist y x/w)^2 ≤ (1+dist y x/w)^2 by nlinarith only [h]).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right h) (by decide))

private theorem weight_interpolate {m t : ℝ} (hg : 0 < g) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (hu : 0 ≤ U) (hd : m*t ≤ 1) (hb : z ≤ U*t^129) :
    m*z ≤ g^(-(1/64):ℝ)*z + g^(127/64:ℝ)*(U*t) := by
  by_cases hh : t ≤ g^(1/64:ℝ)
  · have hx : t^127 ≤ g^(127/64:ℝ) := by
      refine (pow_le_pow_left₀ ht hh 127).trans_eq ?_
      rw [← Real.rpow_mul_natCast hg.le]
      norm_num
    refine (mul_le_mul_of_nonneg_left hb hm).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    calc
      _ = (m*t)*t^127*(U*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) hd).trans hx)
        (by positivity)
  have he : m ≤ g^(-(1/64):ℝ) := by
    rw [Real.rpow_neg hg.le,← one_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge hh) hm).trans hd
  exact (mul_le_mul_of_nonneg_right he hz).trans (le_add_of_nonneg_right (by positivity))

theorem mean_pointwise (hw : 0 < w) (hg : 0 < g) (hu : 0 ≤ U) (x y : UnitTorus)
    (hz : 0 ≤ z) (hb : z ≤ U/w^4 * decay w 16 x y ^ 129) :
    meanWeight (w^2) (y-x) * z ≤
      g^(-(1/64):ℝ)*z + g^(127/64:ℝ)*majorant w U (x,y) :=
  weight_interpolate hg (decay_pos hw _ _ _).le (zero_le_one.trans
    (one_le_meanWeight (by positivity) _)) hz (by positivity) (weight_decay hw x y) hb

end Critical.Stay.Source
