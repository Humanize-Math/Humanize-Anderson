import Critical.Secant

/-!
# Variation of the reciprocal clock at a jump

The two one-sided variance bounds give a common denominator of order
q². Factoring the difference symmetrically leaves the two scaled
velocities v/b and v'/b' in its numerator.
-/
noncomputable section
namespace Critical.LinearFlow

theorem jump_bound {K d e q b v b' v' : ℝ} (hK : 1 ≤ K)
    (hd : 0 < d) (hi : 1/d ≤ K) (he : |e| ≤ K) (hq : 0 < q)
    (hb : 0 < b) (hi₁ : 1/b ≤ K/q) (hv : |v| ≤ K*q)
    (hb' : 0 < b') (hi₂ : 1/b' ≤ K/q) (hv' : |v'| ≤ K*q) :
    |(-v'/(d*b'^2) - e/(d^2*b')) - (-v/(d*b^2) - e/(d^2*b))| ≤
      4*K^6*(|b'-b|+|v'-v|)/q^2 := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have vel {x w : ℝ} (hx : 0 < x) (hi' : 1/x ≤ K/q) (hw : |w| ≤ K*q) :
      |w*(1/x)| ≤ K^2 := by
    rw [abs_mul, abs_of_pos (show 0 < 1/x by positivity)]
    calc
      _ ≤ (K*q)*(K/q) := by gcongr
      _ = K^2 := by field_simp; ring
  have metric : |e*(1/d)| ≤ K^2 := by
    rw [abs_mul, abs_of_pos (show 0 < 1/d by positivity), sq]
    gcongr
  have coeff : |v*(1/b) + v'*(1/b') + e*(1/d)| ≤ 3*K^2 := by
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (vel hb hi₁ hv) (vel hb' hi₂ hv'))) metric
      |>.trans_eq ?_)
    ring
  have numerator :
      |-(v'-v)+(b'-b)*(v*(1/b)+v'*(1/b')+e*(1/d))| ≤
        |v'-v| + |b'-b| * (3*K^2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left coeff (abs_nonneg _))
  have factor :
      (-v'/(d*b'^2) - e/(d^2*b')) - (-v/(d*b^2) - e/(d^2*b)) =
        ((1/b)*(1/b')*(1/d)) * (-(v'-v)+(b'-b)*(v*(1/b)+v'*(1/b')+e*(1/d))) := by
    field_simp
    ring
  rw [factor, abs_mul, abs_of_pos (show 0 < (1/b)*(1/b')*(1/d) by positivity)]
  calc
    _ ≤ ((K/q)*(K/q)*K) * (|v'-v| + |b'-b| * (3*K^2)) := by gcongr
    _ = (K^3*|v'-v|+3*K^5*|b'-b|)/q^2 := by field_simp; ring
    _ ≤ (K^6*|v'-v|+3*K^6*|b'-b|)/q^2 := by gcongr <;> norm_num <;> exact hK
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [show 0 ≤ K^6*|v'-v| by positivity, show 0 ≤ K^6*|b'-b| by positivity]

end Critical.LinearFlow
