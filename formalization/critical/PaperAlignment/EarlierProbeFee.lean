import PaperAlignment.EarlierRate

/-! Scale-normalized cost per active mask. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
set_option maxHeartbeats 920000

def earlierMultiplier (M G L C : ℝ) :=
  M*(G*L*(1+L))*(5+2*C+2*C^2)

theorem earlier_probe_fee {M G L C c S W E Z t D H H' F : ℝ}
    (hm : 0 ≤ M) (hg : 0 ≤ G) (hl : 0 ≤ L) (hc : 1 ≤ c) (hC : 0 ≤ C)
    (ht : 0 < t) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hH : 0 ≤ H) (hH' : 0 ≤ H') (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hd : F ≤ t*E) (he : 1/c ≤ E) (hv : W*(t*C) ≤ S)
    (hp : S ≤ Z*t) (ha : H ≤ Z) (hb : H' ≤ Z) :
    M/t * earlierRateFee G L c (2*S*E + C*(t*C*(W*E+2*D))) (S*C) H H' F ≤
      earlierMultiplier M G L C*(Z*E+D) := by
  have hc' := zero_lt_one.trans_le hc
  have he' : 0 ≤ E := le_trans (by positivity) he
  have hx : 1/c ≤ 1 := (div_le_iff₀ hc').mpr (by rw [one_mul]; exact hc)
  have h₁ : 2*S*E + C*(t*C*(W*E+2*D)) ≤
      2*(Z*t)*E + C*((Z*t)*E+2*(t*C)*D) := by
    rw [show t*C*(W*E+2*D) = W*(t*C)*E+2*(t*C)*D by ring]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) he')
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (hv.trans hp) he') le_rfl) hC)
  have h₂ := mul_le_mul (add_le_add ha hb) hd hF (by positivity)
  have h₃ : 1/c*(S*C+H'*F) ≤ E*((Z*t)*C)+Z*(t*E) := by
    rw [mul_add]
    refine add_le_add (mul_le_mul he (mul_le_mul_of_nonneg_right hp hC) (by positivity) he') ?_
    exact (mul_le_of_le_one_left (by positivity) hx).trans (mul_le_mul hb hd hF hZ)
  unfold earlierRateFee earlierMultiplier
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁ h₂) h₃) (by positivity)) (by positivity)).trans ?_
  have h₄ : (5+2*C)*(Z*E)+2*C^2*D ≤ (5+2*C+2*C^2)*(Z*E+D) := by
    rw [mul_add (5+2*C+2*C^2)]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hD)
  rw [mul_assoc (M*(G*L*(1+L)))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity))
  exact le_of_eq (by field_simp; ring)

end Critical.Shield.Method.Vary.Gauge.Room