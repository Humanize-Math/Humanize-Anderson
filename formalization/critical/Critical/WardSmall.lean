import Critical.WardPrice

/-! Crude upper bound by the first-order variance. This is
used for comparison in L², before the actual variance is known. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

namespace Sixth
variable {q V S ε τ c J N C δ A v w : ℝ}

theorem size (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q)
    (ht : 1 ≤ T) (he : τ = ε^2*T) (hc : S ≤ ε⁻¹^4*C)
    (hm : |c-1| ≤ J*q/ε^2)
    (hC : 0 ≤ C) (h : q*((8*C+4*|J|)*T^4) ≤ 1/3072) :
    8*q*τ^2*S+4*τ*|c-1| ≤ 1/3072 := by
  have ha : τ^2*S ≤ T^4*C := by
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht
        (by decide : (2:ℕ) ≤ 4)) hC))
    apply le_of_eq
    rw [he]
    field_simp
    ring
  have hb : τ*|c-1| ≤ T^4*(|J| * q) := by
    refine (mul_le_mul_of_nonneg_left hm hτ.le).trans ?_
    have hl : T ≤ T^4 := by simpa using pow_le_pow_right₀ ht (by decide : (1:ℕ) ≤ 4)
    have hh := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self J) hq.le)
      (zero_le_one.trans ht)).trans (mul_le_mul_of_nonneg_right hl (by positivity))
    refine le_trans ?_ hh
    apply le_of_eq
    rw [he]
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left ha hq.le,hb,h]

theorem upper (hq : 0 < q) (hu : q ≤ 1) (hs : 8*q*τ^2*S+4*τ*|c-1| ≤ 1/3072)
    (hw : w ≤ 8*τ^2*S) (ha : |A| ≤ τ)
    (hv : |v-(q+q^2*w-4*q*A*(c-1))| ≤ q^2/3072) : v ≤ 2*q := by
  have hh : -(A*(c-1)) ≤ τ*|c-1| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  linarith only [hq,mul_le_mul_of_nonneg_left hu hq.le,mul_le_mul_of_nonneg_left hs hq.le,
    mul_le_mul_of_nonneg_left hw (sq_nonneg q),mul_le_mul_of_nonneg_left hh hq.le,
    (abs_le.mp hv).2]

end Sixth
end Critical.TwoLoop.Return
