import Critical.LinearPath

/-!
# A uniform amplification constant for the tangent flow

The duration only enters through q times the elapsed time. The
exponential multiplier and the accumulated forcing therefore use the
same scale-independent bound C.
-/
noncomputable section
namespace Critical.LinearFlow

def amplify (C : ℝ) : ℝ := Real.exp (2*C^3) * (2*C+C^4)

theorem amplify_ge {C : ℝ} (hc : 1 ≤ C) : C ≤ amplify C := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  have h : 1 ≤ Real.exp (2*C^3) := Real.one_le_exp_iff.mpr (by positivity)
  exact (show C ≤ 2*C+C^4 by linarith [sq_nonneg (C^2)]).trans
    (le_mul_of_one_le_left (by positivity) h)

theorem Path.budget {p : Path} {C : ℝ} (hc : 1 ≤ C) (hd : p.d ≤ C)
    (he : |p.e| ≤ C) (hb : p.B ≤ C*p.q) (ht : p.q*p.elapsed p.n ≤ C)
    (hv : |p.V 0| ≤ C*p.q) (hr : p.error p.n ≤ C*p.q) :
    Real.exp (2*p.d*p.B*p.elapsed p.n) *
      (|p.V 0| + |p.e| * p.B^2*p.elapsed p.n + p.error p.n) ≤ amplify C * p.q := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hq := p.positive
  have hB := p.large
  have htime : 0 ≤ p.elapsed p.n := sub_nonneg.mpr (p.mono (Nat.zero_le _) le_rfl)
  have hexp : Real.exp (2*p.d*p.B*p.elapsed p.n) ≤ Real.exp (2*C^3) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ 2*C*(C*p.q)*p.elapsed p.n := by gcongr
      _ = 2*C^2*(p.q*p.elapsed p.n) := by ring
      _ ≤ 2*C^2*C := by gcongr
      _ = 2*C^3 := by ring
  have hforce : |p.e| * p.B^2*p.elapsed p.n ≤ C^4*p.q := by
    calc
      _ ≤ C*(C*p.q)^2*p.elapsed p.n := by gcongr
      _ = C^3*p.q*(p.q*p.elapsed p.n) := by ring
      _ ≤ C^3*p.q*C := by gcongr
      _ = C^4*p.q := by ring
  have hsum : |p.V 0| + |p.e| * p.B^2*p.elapsed p.n + p.error p.n ≤
      (2*C+C^4)*p.q := by linarith only [hv, hforce, hr]
  have herr := p.error_nonneg (i := p.n) le_rfl
  rw [amplify, mul_assoc (Real.exp (2*C^3))]
  exact mul_le_mul hexp hsum (by positivity) (Real.exp_pos _).le

end Critical.LinearFlow
