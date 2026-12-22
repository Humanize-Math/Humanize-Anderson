import Critical.TransitArcScalarRate

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin LinearFlow Set
set_option maxHeartbeats 320000

variable {N K d e b v R₀ R₁ r t : ℝ}
local notation "H" => Origin.root N

namespace Scalar

theorem Range.velocity (h : Range K N d e b)
    (hn : 0 < N) (hd : d ≤ K) (hb : N*b ≤ K) (hv : |clock N d e b v| ≤ 3) :
    |v| ≤ 4*K^2*b := by
  have hp := h.positive
  have hq := h.regular
  have hk := zero_lt_one.trans_le h.large
  have he : v = -(clock N d e b v*d*(N*b) + e*(1/d))*b := by
    unfold clock LinearFlow.variation
    field_simp
    ring
  have ht := h.slope
  have hi := h.inverse
  calc
    |v| = |clock N d e b v*d*(N*b) + e*(1/d)| * b := by
      nth_rw 1 [he]
      rw [abs_mul,abs_neg,abs_of_pos hq]
    _ ≤ (|clock N d e b v*d*(N*b)| + |e*(1/d)|)*b :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) hq.le
    _ ≤ (3*K*K+K*K)*b := by
      rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (mul_pos hn hq),abs_mul,
        abs_of_pos (by positivity : 0 < 1/d)]
      gcongr
    _ = _ := by ring

theorem Range.capacity (h : Range K N d e b)
    (hn : 0 < N) (hd : d ≤ K) (hb : N*b ≤ K) (hv : |clock N d e b v| ≤ 3) :
    |N*v| ≤ 4*K^3 := by
  rw [abs_mul,abs_of_pos hn]
  exact (mul_le_mul_of_nonneg_left (h.velocity hn hd hb hv) hn.le).trans
    (le_trans (le_of_eq (by ring : N*(4*K^2*b) = 4*K^2*(N*b)))
      ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*K^2)).trans_eq (by ring)))

theorem end_size {b₀ v₀ δ : ℝ} (hn : 1 ≤ N) (hd : 0 ≤ δ)
    (h₀ : |clock N d e b₀ v₀| ≤ 2)
    (h : |clock N d e b v-clock N d e b₀ v₀| ≤ N^(-(2*δ))/64) :
    |clock N d e b v| ≤ 3 := by
  have hu : N^(-(2*δ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith only [hd])
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h,abs_le.mp h₀,hu]

end Scalar
end Critical.Tangent.Cubic.Feed
