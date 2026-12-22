import Critical.TransitArcScalarRate

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open Origin
set_option maxHeartbeats 320000

variable {N b v d e d' e' r t Y Z : ℝ}
local notation "H" => Origin.root N

theorem small_weight (hn : Wide N) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^25)
    (hd : |d'-d| ≤ 1/(H)^95) (he : |e'-e| ≤ 1/(H)^95) :
    |(d'-d)*b^2| + |2*(d'-d)*b*v| + |(e'-e)*b^2| ≤ residual N r t/2 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hu := zero_lt_one.trans_le hh
  have h₀ : |b| ≤ 1/(H)^25 := hb.trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ hh (by decide)))
  have h₁ := mul_le_mul hb h₀ (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hb hv (abs_nonneg _) (by positivity)
  rw [sq b,mul_assoc (2*(d'-d))]
  simp only [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have hr : 8 ≤ (H)^15 := (show 8 ≤ H by linarith only [hn.2.1]).trans (le_self_pow₀ hh (by decide))
  refine (add_le_add (add_le_add (mul_le_mul hd h₁ (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two) h₂ (by positivity) (by positivity)))
    (mul_le_mul he h₁ (by positivity) (by positivity))).trans ?_
  have hd' : 1/(H)^204 ≤ residual N r t := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos (r-t)).le) (by positivity))
    rw [one_div_mul_one_div]
    congr 1
    rw [show (204:ℕ)=100+4+100 by decide,pow_add,pow_add,hundred hp]
  refine le_trans ?_ (div_le_div_of_nonneg_right hd' zero_le_two)
  generalize ha : H = A at *
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ A^204)]

theorem absorb (hn : Wide N) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^25)
    (hd : |d'-d| ≤ 1/(H)^95) (he : |e'-e| ≤ 1/(H)^95)
    (h : |Y-d'*b^2| + |Z-(2*d'*b*v+e'*b^2)| ≤ residual N r t/2) :
    |Y-d*b^2| + |Z-(2*d*b*v+e*b^2)| ≤ residual N r t := by
  have hh := small_weight (r:=r) (t:=t) hn hb hv hd he
  have ha := abs_sub_le Y (d'*b^2) (d*b^2)
  have hc := abs_sub_le Z (2*d'*b*v+e'*b^2) (2*d*b*v+e*b^2)
  rw [← sub_mul] at ha
  rw [show 2*d'*b*v+e'*b^2 - (2*d*b*v+e*b^2) =
    2*(d'-d)*b*v + (e'-e)*b^2 by ring] at hc
  linarith only [h,hh,ha,hc,abs_add_le (2*(d'-d)*b*v) ((e'-e)*b^2)]

end Critical.Tangent.Cubic.Feed.Scalar
