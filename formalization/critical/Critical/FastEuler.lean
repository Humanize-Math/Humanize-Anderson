import Critical.FastDiscrete

/-! Local truncation cost of the variance equation and its first
variation. The cost is explicit in the actual measured values, so
no a priori bound for intermediate velocities is required here. -/
noncomputable section
namespace Critical.LinearFlow.Compare
set_option maxHeartbeats 460000
variable {b v d e c s z : ℝ}

private theorem first (_hz : 0 ≤ z) (hu : z ≤ 1/2) (hb : 0 < b) :
    |b/(1-z) - (b+b*z)| ≤ 2*b*z^2 := by
  have hp : 0 < 1-z := by linarith
  rw [show b/(1-z) - (b+b*z) = (b*z^2)/(1-z) by field_simp; ring,
    abs_of_nonneg (by positivity),div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hb.le (sq_nonneg z))]

private theorem marked (hz : 0 ≤ z) (hu : z ≤ 1/2) (v r : ℝ) :
    |(v+r)/(1-z)^2-(v+2*v*z+r)| ≤ 12*|v| *z^2 + 8*|r| *z := by
  have hp : 0 < 1-z := by linarith
  have he : (v+r)/(1-z)^2-(v+2*v*z+r) = (v*z^2*(3-2*z) + r*z*(2-z))/(1-z)^2 :=
    by field_simp; ring
  have hb : (1:ℝ)/4 ≤ (1-z)^2 := by nlinarith
  rw [he,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
  refine (abs_add_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hb (by positivity)))
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_sq,abs_of_nonneg hz,
    abs_of_nonneg (show 0 ≤ 3-2*z by linarith),
    abs_of_nonneg (show 0 ≤ 2-z by linarith)]
  linarith only [mul_nonneg (abs_nonneg v) (pow_nonneg hz 3),
    mul_nonneg (abs_nonneg r) (sq_nonneg z)]

def localError (d e b v h : ℝ) :=
  (2*b+12*|v|)*(d*b*h)^2 + 8*|e*b^2*h| *(d*b*h)

theorem euler (hd : 0 < d) (hb : 0 < b) (ht : c ≤ s)
    (hu : d*b*(s-c) ≤ 1/2) (v e : ℝ) :
    |advance d b c s - (b+d*b^2*(s-c))| +
    |push d e b v c s - (v+(2*d*b*v+e*b^2)*(s-c))| ≤ localError d e b v (s-c) := by
  have hz := mul_nonneg (mul_pos hd hb).le (sub_nonneg.mpr ht)
  rw [advance,push,denom,show d*b^2*(s-c) = b*(d*b*(s-c)) by ring,
    show v+(2*d*b*v+e*b^2)*(s-c) = v+2*v*(d*b*(s-c))+e*b^2*(s-c) by ring]
  exact (add_le_add (first hz hu hb) (marked hz hu v (e*b^2*(s-c)))).trans_eq
    (by unfold localError; ring)

theorem step_bound {X Y X' Y' Z Z' A B : ℝ} (hd : 0 < d) (hb : 0 < b) (ht : c ≤ s)
    (hu : d*b*(s-c) ≤ 1/2) (hx : X = b+Z) (hy : Y = v+Z')
    (hf : |Z - d*b^2*(s-c)| + |Z' - (2*d*b*v+e*b^2)*(s-c)| ≤ A)
    (hj : |X'-X| + |Y'-Y| ≤ B) :
    |X'-advance d b c s| + |Y'-push d e b v c s| ≤ A+B+localError d e b v (s-c) := by
  have hh (x y z u v : ℝ) (he : y = u+v) (r : ℝ) :
      |x-z| ≤ |x-y|+|v-r|+|z-(u+r)| := by
    have hg := abs_sub_le x (u+r) z
    rw [abs_sub_comm (u+r) z] at hg
    refine hg.trans (add_le_add_right ((abs_sub_le x y _).trans ?_) _)
    rw [he,add_sub_add_left_eq_sub]
  linarith only [hh X' X (advance d b c s) b Z hx (d*b^2*(s-c)),
    hh Y' Y (push d e b v c s) v Z' hy ((2*d*b*v+e*b^2)*(s-c)),
    hf,hj,euler hd hb ht hu v e]

end Critical.LinearFlow.Compare

