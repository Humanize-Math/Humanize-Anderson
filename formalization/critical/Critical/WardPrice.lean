import Critical.LoopWindow

/-! Scaling of the two degree-six errors. Under the physical
mass bound both contributions fit in a single q² N^(-δ) allowance,
uniformly over all truncations of the Fourier modes. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

namespace Sixth
variable {q V S ε τ c J N C δ : ℝ}

theorem scaled (hε : 0 < ε) (hτ : 0 < τ) (hq : 0 < q)
    (ht : 1 ≤ T) (he : τ = ε^2*T) (hs : 0 ≤ S) (hc : S ≤ ε⁻¹^4*C)
    (hm : |c-1| ≤ J*q/ε^2) :
    30*q^3*τ^4*S^2+8*q*(τ*(c-1))^2 ≤
      q^2*(q*((30*C^2+8*J^2)*T^4)) := by
  have ha : τ^2*S ≤ T^2*C := by
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq ?_
    rw [he]
    field_simp
    ring
  have hb : |τ*(c-1)| ≤ T*(J*q) := by
    rw [abs_mul,abs_of_pos hτ]
    refine (mul_le_mul_of_nonneg_left hm hτ.le).trans_eq ?_
    rw [he]
    field_simp
    ring
  have hd := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hs) ha 2
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hh
  have hu : T^2 ≤ T^4 := pow_le_pow_right₀ ht (by decide)
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ q^3 by positivity),
    mul_le_mul_of_nonneg_left hh hq.le,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ q^3*J^2 by positivity)]

theorem rate (hn : 1 ≤ N) (hd : δ ≤ 1/100) (hu : T^2 ≤ N^(1/8:ℝ))
    (hC : 0 ≤ C) (hc : 196608*C ≤ N^(1/2:ℝ)) (hq : q ≤ 64/N) :
    q*(C*T^4) ≤ N^(-δ)/3072 := by
  have hp := zero_lt_one.trans_le hn
  have hh : T^4 ≤ N^(1/4:ℝ) := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,show (1/4:ℝ) = 1/8+1/8 by norm_num,
      Real.rpow_add hp,← sq]
    exact pow_le_pow_left₀ (sq_nonneg _) hu 2
  calc
    _ ≤ 64/N*(C*N^(1/4:ℝ)) :=
      mul_le_mul hq (mul_le_mul_of_nonneg_left hh hC) (by positivity) (by positivity)
    _ = 196608*C*N^((1/4:ℝ)-1)/3072 := by rw [Real.rpow_sub_one hp.ne']; ring
    _ ≤ N^(1/2:ℝ)*N^((1/4:ℝ)-1)/3072 := by gcongr
    _ = N^((1/2:ℝ)+(1/4-1))/3072 := by rw [Real.rpow_add hp]
    _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
      (by linarith only [hd])) (by norm_num)

end Sixth
end Critical.TwoLoop.Return
