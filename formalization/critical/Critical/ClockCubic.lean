import Critical.Endpoint

/-!
# The microscopic variance from the two cubic expansions

Here `t` denotes the square of the lower radius.  The unscaled scalar
`M` is q Iε − (c − 1), `m` is the measured mean, and `Z` is twice the
lattice sum. The six errors receive equal shares of the final budget.
-/
noncomputable section
namespace Critical.TwoLoop.Endpoint

def microscopicSquare (p : Endpoint) : ℝ := Real.exp (2 * p.run.time 0)

structure CubicTest (p : Endpoint) (K a : ℝ) : Prop where
  expansions : ∃ m M Z : ℝ,
    |m - p.microscopicSquare*M| ≤ p.q*(K*a)/24 ∧
    |p.b₀ - (p.q + p.q^2*Z + 4*p.q*(1-Real.exp (-p.microscopicSquare))*M)| ≤
      p.q^2*(K*a)/6 ∧
    |m + (p.D/8)*p.b₀| ≤ p.q*(K*a)/24 ∧
    |Z - (p.D*(p.run.time 0 + p.L) + p.A)| ≤ K*a/6
  close : p.D * |p.b₀ - p.q| ≤ p.q*(K*a)/3
  radius : p.D * p.microscopicSquare ≤ K*a/3

namespace CubicTest

theorem zero_mode {t : ℝ} (ht : 0 < t) :
    0 < 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t ∧
    |1 - (1-Real.exp (-t))/t| ≤ t := by
  have h₁ : 1-Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂
  refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)), h₁, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one ht).mpr h₁)), sub_le_comm,
    le_div_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_left h₁ ht.le]

private theorem combine {q D t m M Z T b e E : ℝ}
    (hq : 0 < q) (hD : 0 < D) (ht : 0 < t)
    (h₀ : b = q + q^2*(T-D/2+e))
    (hm : |m-t*M| ≤ q*E/24)
    (hb : |b-(q+q^2*Z+4*q*(1-Real.exp (-t))*M)| ≤ q^2*E/6)
    (hr : |m+(D/8)*b| ≤ q*E/24)
    (hz : |Z-T| ≤ E/6)
    (hc : D*|b-q| ≤ q*E/3) (hd : D*t ≤ E/3) :
    |e| ≤ E := by
  let r := (1-Real.exp (-t))/t
  obtain ⟨hp, hu, he⟩ := zero_mode ht
  have hpos : 0 < r := div_pos hp ht
  have hone : r ≤ 1 := (div_le_one ht).mpr hu
  have shrink (x : ℝ) : |r*x| ≤ |x| := by
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_left (abs_nonneg x) hone
  have hmean := (shrink _).trans (show |t*M-m| ≤ q*E/24 by rw [abs_sub_comm]; exact hm)
  have hback := (shrink _).trans hr
  have hclose : |r*(D*(q-b))| ≤ q*E/3 := by
    apply (shrink _).trans
    rw [abs_mul, abs_of_pos hD, abs_sub_comm q b]
    exact hc
  have hrad : |D*(1-r)| ≤ E/3 := by
    rw [abs_mul, abs_of_pos hD]
    exact (mul_le_mul_of_nonneg_left he hD.le).trans hd
  have hsum : q^2*e =
      (b-(q+q^2*Z+4*q*(1-Real.exp (-t))*M)) + q^2*(Z-T) +
      (4*q)*(r*(t*M-m)) + (4*q)*(r*(m+(D/8)*b)) +
      (q/2)*(r*(D*(q-b))) + (q^2/2)*(D*(1-r)) := by
    rw [show 1-Real.exp (-t) = r*t from (div_mul_cancel₀ _ ht.ne').symm, h₀]
    ring
  have scale {x B : ℝ} (h : |x| ≤ B) (y : ℝ) (hy : 0 < y) :
      -(y*B) ≤ y*x ∧ y*x ≤ y*B := by
    rw [← abs_le, abs_mul, abs_of_pos hy]
    exact mul_le_mul_of_nonneg_left h hy.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  rw [show q^2*|e| = |q^2*e| by rw [abs_mul, abs_of_pos (sq_pos_of_pos hq)],
    hsum, abs_le]
  constructor <;> linarith only [abs_le.mp hb, scale hz (q^2) (by positivity),
    scale hmean (4*q) (by positivity), scale hback (4*q) (by positivity),
    scale hclose (q/2) (by positivity), scale hrad (q^2/2) (by positivity)]

theorem bound {p : Endpoint} {K a : ℝ} (h : p.CubicTest K a) : |p.e| ≤ K*a := by
  obtain ⟨m, M, Z, hm, hb, hr, hz⟩ := h.expansions
  exact combine (T := p.D*(p.run.time 0 + p.L) + p.A) (t := p.microscopicSquare)
    p.hq p.hD (Real.exp_pos _) (p.hlow.trans (by rw [p.hU]))
    hm hb hr hz h.close h.radius

end CubicTest
end Critical.TwoLoop.Endpoint
