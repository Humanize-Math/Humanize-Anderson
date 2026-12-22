import Critical.AnnulusFreeWindow

noncomputable section
namespace Critical.Tangent.FreeSum
set_option maxHeartbeats 420000

theorem twin_loss {N A P θ g R H ε : ℝ} (hn : 64 ≤ N) (ha : N ≤ A)
    (ht : 0 < θ) (hg : 0 < g) (hr : 0 ≤ R) (hu : R ≤ 2*H) (hh : 0 ≤ H)
    (hε : 153*H/N^5 ≤ ε) :
    2*(g/N^10)*(allowance N θ^6*((N^θ)⁻¹*R/g)) +
      2*Real.exp ((P+18)*A)*(2*Real.exp (-((P+62)*A))+Real.exp (-((P+62)*A)))*
        (Real.exp (36*A)*H) ≤ ε/8 := by
  have hn' : 1 ≤ N := by linarith
  have hN := zero_lt_one.trans_le hn'
  have hq : allowance N θ^6 * (N^θ)⁻¹ ≤ 1 := by
    rw [allowance,←Real.rpow_mul_natCast hN.le,←Real.rpow_neg hN.le,←Real.rpow_add hN]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by push_cast;linarith)
  have he : Real.exp (-8*A) ≤ (N^8)⁻¹ := by
    rw [neg_mul,Real.exp_neg]
    refine inv_anti₀ (by positivity : 0 < N^8) ?_
    have hu' := pow_le_pow_left₀ hN.le (ha.trans (show A ≤ Real.exp A by
      linarith only [Real.add_one_le_exp A])) 8
    rw [←Real.exp_nat_mul] at hu'
    simpa using hu'
  calc
    _ = 2*(allowance N θ^6*(N^θ)⁻¹)*R/N^10 + 6*Real.exp (-8*A)*H := by
      rw [show -8*A = ((P+18)*A + -((P+62)*A)) + 36*A by ring,Real.exp_add,
        Real.exp_add ((P+18)*A)]
      field_simp
      ring
    _ ≤ 2*1*(2*H)/N^5 + 6*(N^5)⁻¹*H := by
      have h₁ := pow_le_pow_right₀ hn' (by decide : 5 ≤ 10)
      have h₂ : Real.exp (-8*A) ≤ (N^5)⁻¹ :=
        he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn' (by decide)))
      have hv : 0 ≤ allowance N θ := by unfold allowance; positivity
      gcongr
    _ = 10*H/N^5 := by ring
    _ ≤ ε/8 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),div_mul_eq_mul_div]
      exact le_trans (div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)) hε

end Critical.Tangent.FreeSum
