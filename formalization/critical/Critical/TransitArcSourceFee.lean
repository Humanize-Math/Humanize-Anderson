import Critical.TransitArcSourceEdge
import Critical.TransitArcOriginProfile

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 420000
variable {H s σ L N r t : ℝ}

def meanSize (H : ℝ) := 1/H^75
def tangentSize (H σ : ℝ) := σ/H^30
def pairSize (N σ r t : ℝ) := σ/Origin.root N^8 * (1/N + Real.exp (r-t))

theorem edge_price (hh : 1 ≤ H) (_hs : 0 ≤ s) (ht : s ≤ 1/H^100)
    (hl : 0 ≤ L) (hu : L ≤ σ) :
    edgePrice s (meanSize H) (tangentSize H σ) L ≤ 1000000000*σ/H^105 := by
  have hp := zero_lt_one.trans_le hh
  have hx := hl.trans hu
  unfold edgePrice meanSize tangentSize
  calc
    _ ≤ 4*(1210*(1/H^75))*(σ/H^30) + 2*(1/H^100)*(1210*(1/H^75))*(512*σ) +
          (1210*(1/H^75))*(1210*(1/H^75))*(512*σ) := by gcongr
    _ = 4840*σ/H^105 + 1239040*σ/H^175 + 749619200*σ/H^150 := by
      field_simp
      ring
    _ ≤ 4840*σ/H^105 + 1239040*σ/H^105 + 749619200*σ/H^105 := by gcongr <;> first | assumption | norm_num
    _ ≤ _ := by
      rw [← add_div,← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hx]) (by positivity)

theorem mean_price (hh : 512 ≤ Origin.root N) (hl : 0 ≤ L) (hu : L ≤ σ) :
    2*meanSize (Origin.root N)*L ≤ driftScale N σ := by
  have hp : 1 ≤ Origin.root N := by linarith only [hh]
  have hh' := zero_lt_one.trans_le hp
  have he : 2*Origin.root N^2 ≤ Origin.root N^75 := by
    refine le_trans ?_ (pow_le_pow_right₀ hp (by decide : 3 ≤ 75))
    rw [pow_succ]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (by linarith only [hh]) (sq_nonneg _))
  unfold meanSize driftScale
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm σ]
  refine le_trans ?_ (mul_le_mul he hu hl (by positivity))
  exact le_of_eq (by ring)

end Critical.Tangent.Cubic.Feed
