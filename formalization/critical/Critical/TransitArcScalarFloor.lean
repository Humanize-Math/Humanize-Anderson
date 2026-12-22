import Critical.TransitArcScalarSweep

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open Set Origin
set_option maxHeartbeats 320000

variable {N r t y d C K : ℝ} {tick : ℕ → ℝ} {i j : ℕ} {B : ℕ → ℝ → ℝ}

def Law (N r d : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∃ E, HasDerivAt f (d*(f u)^2 + E) u ∧ |E| ≤ residual N r u

def Crossings (tick : ℕ → ℝ) (i j : ℕ) (B : ℕ → ℝ → ℝ) (N : ℝ) :=
  ∀ n ∈ Ico i j, |B (n+1) (tick (n+1)) - B n (tick (n+1))| ≤ 1/N^9

theorem short_jump {x y : ℝ} (hn : 1 ≤ N) (hx : |x-y| ≤ 1/N^9) :
    |N*x-N*y| ≤ 1/N^3 := by
  have hp := zero_lt_one.trans_le hn
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hx hp.le).trans (le_trans
    (le_of_eq (show N*(1/N^9)=1/N^8 by field_simp; ring)) (one_div_le_one_div_of_le
      (by positivity) (pow_le_pow_right₀ hn (by decide))))

theorem Interval.lower (h : Interval tick i j r y N) (hd : 0 < d)
    (hf : Each tick i j r y (fun n => Law N r d (B n)))
    (hj : Crossings tick i j B N) (h₀ : 3/2 ≤ N*B i r) :
    Each tick i j r y (fun n u => 1 ≤ N*B n u) := by
  have hp := zero_lt_one.trans_le h.wide.1
  have ht : 10 ≤ root N := by linarith only [h.wide.2.1]
  have hr : 10 ≤ root N^2 := ht.trans (le_self_pow₀ (by linarith only [ht]) (by decide))
  have hs : 5/root N^2 ≤ 1/2 :=
    (div_le_iff₀ (by linarith only [hr] : 0 < root N^2)).mpr (by linarith only [hr])
  have hl : Each tick i j r y (fun n u =>
      N * B i r ≤ N * B n u + 0*(u-r) + 5/root N^2) := by
    refine h.accumulate (Y:=fun n u => N*B n u) (C:=0) ?_ ?_
    · intro n hn u hu hv
      obtain ⟨E,he,hE⟩ := hf n hn u hu hv
      exact ⟨_,he.const_mul N,by
        linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hE).1 hp.le,
          show 0 ≤ N*d*(B n u)^2 by positivity]⟩
    intro n hn
    linarith only [(abs_le.mp (short_jump h.wide.1 (hj n hn))).1]
  exact fun n hn u hu hv => by linarith only [hl n hn u hu hv,h₀,hs]

theorem recip_jump {x y D : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : |x-y| ≤ D) :
    1/y ≤ 1/x + D := by
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hy
  have hd := (abs_nonneg _).trans h
  have hu := le_mul_of_one_le_right hd (one_le_mul_of_one_le_of_one_le hx hy)
  have he : 1/y - 1/x = (x-y)/(x*y) := by field_simp; ring_nf; simp
  have hv := (div_le_iff₀ (mul_pos hp hq)).mpr ((abs_le.mp h).2.trans hu)
  linarith only [he,hv]

end Critical.Tangent.Cubic.Feed.Scalar
