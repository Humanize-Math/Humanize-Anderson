import Critical.TransitArcSourceRate

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 320000
variable {s r t N σ L : ℝ}


def packet (N σ : ℝ) := Origin.root N^4 * σ

theorem Wide.packet_price (h : Wide N) (hs : 0 ≤ s) (ht : s ≤ 1/N) (hl : 0 ≤ L) (hx : 0 ≤ σ) :
    128*Stay.traceMass*pairSize N (packet N σ) r t +
      2*edgePrice s (meanSize (Origin.root N)) (tangentSize (Origin.root N) σ) L ≤
      driftRate N (σ+L) r t := by
  obtain ⟨hn,hb,hc⟩ := h
  have hp := zero_lt_one.trans_le hn
  have hh : 1 ≤ Origin.root N := by linarith only [hb]
  have hk := zero_lt_one.trans_le hh
  have hu : L ≤ σ + L := le_add_of_nonneg_left hx
  have he : 256*Stay.traceMass ≤ Origin.root N^2 :=
    hc.trans (le_self_pow₀ hh (by decide))
  have hf : 4000000000 ≤ Origin.root N^3 := hb.trans (le_self_pow₀ hh (by decide))
  have hv : 128*Stay.traceMass*pairSize N (packet N σ) r t ≤ driftRate N (σ+L) r t/2 := by
    unfold pairSize driftRate driftScale
    rw [show packet N σ/Origin.root N^8 = σ/Origin.root N^4 by
      unfold packet;field_simp;ring]
    rw [← mul_assoc, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hl) (sq_nonneg _)) zero_le_two)
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ σ * Origin.root N^2 by positivity)]
  have hw := edge_price hh hs (show s ≤ 1/Origin.root N^100 by rw [hundred hp]; exact ht) hl hu
  have hw' : tangentSize (Origin.root N) σ ≤ tangentSize (Origin.root N) (σ+L) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hl) (by positivity)
  have he' : edgePrice s (meanSize (Origin.root N)) (tangentSize (Origin.root N) σ) L ≤
      edgePrice s (meanSize (Origin.root N)) (tangentSize (Origin.root N) (σ+L)) L := by
    unfold edgePrice meanSize
    gcongr
  have hm : 4*(1000000000*(σ+L)/Origin.root N^105) ≤ driftRate N (σ+L) r t := by
    unfold driftRate driftScale
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos (r-t)).le) (by positivity))
    rw [show 1/N = 1/Origin.root N^100 by rw [hundred hp]]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (σ+L) * Origin.root N^102 by positivity)]
  linarith only [hv,hw,hm,he']

end Critical.Tangent.Cubic.Feed
