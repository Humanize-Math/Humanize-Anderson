import Critical.TransitArcScalarFloor

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open Set Origin
set_option maxHeartbeats 320000

variable {N r t y d C K : ℝ} {tick : ℕ → ℝ} {i j : ℕ} {B : ℕ → ℝ → ℝ}

theorem recip_rate {b E R : ℝ} (hn : 0 < N) (hb : 1 ≤ N*b) (he : |E| ≤ R) :
    -(N*R) ≤ -(N*(d*b^2+E))/(N*b)^2 + d/N := by
  have ht := zero_lt_one.trans_le hb
  have h₀ := pos_of_mul_pos_right ht hn.le
  rw [show -(N*(d*b^2+E))/(N*b)^2 + d/N = -(N*E)/(N*b)^2 by field_simp; ring,
    neg_div,neg_le_neg_iff]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp he).2 hn.le)
    (sq_nonneg _)).trans (div_le_self (mul_nonneg hn.le ((abs_nonneg _).trans he)) (one_le_pow₀ hb))

theorem Interval.inverse (h : Interval tick i j r y N)
    (hf : Each tick i j r y (fun n => Law N r d (B n)))
    (hj : Crossings tick i j B N)
    (hl : Each tick i j r y (fun n u => 1 ≤ N*B n u)) :
    Each tick i j r y (fun n u =>
      1/(N*B i r) ≤ 1/(N*B n u) + (d/N)*(u-r) + 5/root N^2) := by
  have hp := zero_lt_one.trans_le h.wide.1
  refine h.accumulate (Y:=fun n u => 1/(N*B n u)) (C:=d/N) ?_ ?_
  · intro n hn u hu hv
    obtain ⟨E,he,hE⟩ := hf n hn u hu hv
    have hh := hl n hn u hu hv
    have h₀ := (zero_lt_one.trans_le hh).ne'
    simp only [one_div]
    refine ⟨_,(he.const_mul N).inv h₀,?_⟩
    exact recip_rate hp hh hE
  intro n hn
  have hu : tick (n+1) ∈ Icc r y :=
    ⟨h.left.2.trans (h.mono (Nat.succ_le_succ hn.1)),(h.mono hn.2).trans h.right.1⟩
  have hx := hl (n+1) ⟨hn.1.trans (Nat.le_succ n),hn.2⟩ _
    (left_mem_Icc.mpr (h.mono (Nat.le_succ (n+1)))) hu
  have hy := hl n ⟨hn.1,hn.2.le⟩ _ (right_mem_Icc.mpr (h.mono (Nat.le_succ n))) hu
  exact recip_jump hx hy (short_jump h.wide.1 (hj n hn))

end Critical.Tangent.Cubic.Feed.Scalar
