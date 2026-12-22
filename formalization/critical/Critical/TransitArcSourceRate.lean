import Critical.TransitArcSourceFee

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 320000
variable {s r t N σ L : ℝ}

def Wide (N : ℝ) :=
  1 ≤ N ∧ 4000000000 ≤ Origin.root N ∧ 256*Stay.traceMass ≤ Origin.root N

theorem wide : ∀ᶠ N in Filter.atTop, Wide N := by
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ),
    grows.eventually (Filter.eventually_ge_atTop 4000000000),
    grows.eventually (Filter.eventually_ge_atTop (256*Stay.traceMass))] with N hn hh ht
  exact ⟨hn,hh,ht⟩

theorem Wide.price (h : Wide N) (hs : 0 ≤ s) (ht : s ≤ 1/N) (hl : 0 ≤ L) (hu : L ≤ σ) :
    128*Stay.traceMass*pairSize N σ r t +
      2*edgePrice s (meanSize (Origin.root N)) (tangentSize (Origin.root N) σ) L ≤
      driftRate N σ r t := by
  obtain ⟨hn,hb,hc⟩ := h
  have hp := zero_lt_one.trans_le hn
  have hh : 1 ≤ Origin.root N := by linarith only [hb]
  have hk := zero_lt_one.trans_le hh
  have hx := hl.trans hu
  have he : 256*Stay.traceMass ≤ Origin.root N^6 :=
    hc.trans (le_self_pow₀ hh (by decide))
  have hf : 4000000000 ≤ Origin.root N^3 := hb.trans (le_self_pow₀ hh (by decide))
  have hv : 128*Stay.traceMass*pairSize N σ r t ≤ driftRate N σ r t/2 := by
    unfold pairSize driftRate driftScale
    rw [← mul_assoc, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ σ * Origin.root N^2 by positivity)]
  have hw := edge_price hh hs (show s ≤ 1/Origin.root N^100 by rw [hundred hp]; exact ht) hl hu
  have hm : 4*(1000000000*σ/Origin.root N^105) ≤ driftRate N σ r t := by
    unfold driftRate driftScale
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos (r-t)).le) (by positivity))
    rw [show 1/N = 1/Origin.root N^100 by rw [hundred hp]]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ σ * Origin.root N^102 by positivity)]
  linarith only [hv,hw,hm]

end Critical.Tangent.Cubic.Feed
