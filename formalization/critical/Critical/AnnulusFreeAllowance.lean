import Critical.AnnulusFreeRecoveryScale

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
set_option maxHeartbeats 630000

variable {N θ H : ℝ} {n : ℕ} [NeZero n]

theorem View.envelope_small (v : View n N θ) {C : ℝ} (hn : 64 ≤ N)
    (ht : θ ≤ 1/100000000) (hp : Price N θ C) (hu : (n:ℝ)*v.w ≤ 2*Real.exp 1*N^θ) :
    v.envelope ≤ 8*N^(1/1000:ℝ) := by
  have hh : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hw := v.positive
  have hN := hp.positive
  have hk : 1 ≤ N := by linarith
  have hc : (n:ℝ)*v.w ≤ 8*N^θ := by
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h₀ : Real.exp ((1:ℝ)/2) ≤ 2 := by
      rw [show (1:ℝ)/2 = -(-(1/2)) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [Real.add_one_le_exp (-(1:ℝ)/2)]
    have he := pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2
    rw [sq,←Real.exp_add,add_halves] at he
    linarith only [he]
  have he : allowance N θ*(N^θ)^2 ≤ N^(1/1000:ℝ) := by
    rw [allowance,← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le hk (by push_cast;linarith only [ht])
  rw [View.envelope,show Weight.profile_bound.choose^2 / ((1/(n:ℝ))^2/v.w^2) =
    Weight.profile_bound.choose^2 * ((n:ℝ)*v.w)^2 by field_simp; ring_nf; exact Or.inl trivial]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2)
    (sq_nonneg _)).trans ?_
  calc
    _ = (64*Weight.profile_bound.choose^2)*(N^θ)^2 := by ring
    _ ≤ (8*allowance N θ)*(N^θ)^2 := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hp.projection,sq_nonneg Weight.profile_bound.choose]) (sq_nonneg _)
    _ ≤ 8*N^(1/1000:ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem receiver_price (hn : 64 ≤ N) (hh : 0 ≤ H) (ht : θ ≤ 1/100000000)
    (hq : 4096 ≤ allowance N θ) {e : ℝ} (he : 0 ≤ e)
    (hu : e ≤ 8*N^(1/1000:ℝ)) :
    let b := N^(-1/7:ℝ)*H
    b+(b+b)+(b+b)+(b+b)+b ≤ (N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*e)/8 := by
  intro b
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  have hu' : 2+4*e ≤ 34*N^(1/1000:ℝ) := by
    linarith only [hu,Real.one_le_rpow hn' (show (0:ℝ) ≤ 1/1000 by norm_num)]
  have hK : 34816 ≤ allowance N θ ^ 2 :=
    le_trans (by norm_num : (34816:ℝ) ≤ 4096^2) (pow_le_pow_left₀ (by norm_num) hq _)
  have hc : allowance N θ ^ 2 * N^(-1/7:ℝ) * N^(1/1000:ℝ) ≤
      N^(1/5000:ℝ)*N^(-1/8:ℝ) := by
    rw [allowance,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      ← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by push_cast;linarith only [ht])
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),le_div_iff₀ (by positivity)]
  have hb : 0 ≤ b := by unfold b; positivity
  calc
    _ ≤ (b+(b+b)+(b+b)+(b+b)+b)*8*(34*N^(1/1000:ℝ)) := by gcongr
    _ = 34816 * N^(-1/7:ℝ) * N^(1/1000:ℝ) * H/8/2 := by unfold b; ring
    _ ≤ allowance N θ^2 * N^(-1/7:ℝ) * N^(1/1000:ℝ) * H/8/2 := by gcongr
    _ ≤ _ := by gcongr

end Critical.Tangent.FreeSum
