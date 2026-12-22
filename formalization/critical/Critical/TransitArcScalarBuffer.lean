import Critical.TransitArcScalarRecip

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open Set Origin
set_option maxHeartbeats 320000

variable {N r t y d C K β M g H : ℝ} {tick : ℕ → ℝ} {i j : ℕ} {B : ℕ → ℝ → ℝ}

theorem clock_margin (hn : 0 < N) (hm : N ≤ M) (hb : 0 < β)
    (hd : 0 < d) (hr : -M ≤ r) (ht : t ≤ -(2*β)*M)
    (hc : (1-2*β/1000)*M ≤ C) (hclock : 1/(N*g^2) = d/N*C)
    (hH : 2 ≤ d*β*H) (hp : 0 < H) :
    (d/N)*(t-r)+2/H ≤ 1/(N*g^2) := by
  have hh : t-r+β*N ≤ C := by
    linarith only [hc,ht,hr,mul_le_mul_of_nonneg_left hm hb.le,mul_pos hb hn]
  rw [hclock]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (div_nonneg hd.le hn.le))
  rw [mul_add,show d/N*(β*N)=d*β by field_simp; ring]
  exact add_le_add le_rfl ((div_le_iff₀ hp).mpr hH)

theorem Interval.band (h : Interval tick i j r y N) (hd : 0 < d)
    (hf : Each tick i j r y (fun n => Law N r d (B n)))
    (hj : Crossings tick i j B N)
    (hx : 2 ≤ N*g^2) (hb : |N*B i r-N*g^2| ≤ 1/root N^2)
    (hH : 1 ≤ H) (hN : 6*H ≤ root N^2)
    (hclock : ∀ t ≤ y, (d/N)*(t-r)+2/H ≤ 1/(N*g^2)) :
    Each tick i j r y (fun n u => 1/H ≤ N*B n u ∧ N*B n u ≤ H) := by
  have hp := zero_lt_one.trans_le hH
  have hr : 2 ≤ root N^2 := by linarith only [hN,hH]
  have hr' := zero_lt_two.trans_le hr
  have hh := one_div_le_one_div_of_le zero_lt_two hr
  have h₀ : 3/2 ≤ N*B i r := by linarith only [(abs_le.mp hb).1,hx,hh]
  have hl := h.lower hd hf hj h₀
  have hz := h.inverse hf hj hl
  have hs : 1/(N*g^2) ≤ 1/(N*B i r) + 1/root N^2 :=
    recip_jump (by linarith only [h₀]) (by linarith only [hx]) hb
  have ht : 6/root N^2 ≤ 1/H := (div_le_div_iff₀ hr' hp).mpr (by linarith only [hN])
  intro n hn u hu hv
  have hl' := hl n hn u hu hv
  refine ⟨(div_le_self zero_le_one hH).trans hl',?_⟩
  have hu' := hclock u hv.2
  have hv' := hz n hn u hu hv
  have hh' : 1/H ≤ 1/(N*B n u) := by
    simp only [div_eq_mul_inv] at hs ht hu' hv' ⊢
    linarith only [hs,ht,hu',hv']
  simpa only [one_mul] using (div_le_div_iff₀ hp (zero_lt_one.trans_le hl')).mp hh'

end Critical.Tangent.Cubic.Feed.Scalar
