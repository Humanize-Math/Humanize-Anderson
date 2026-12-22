import Critical.AnnulusFreeWindow
noncomputable section
namespace Critical.Tangent.FreeSum
set_option maxHeartbeats 280000
variable {N θ A g Y R H h : ℝ}

theorem green_absorb (hn : 1 ≤ N) (ha : N ≤ A) (ht : 0 ≤ θ)
    (hg : 0 < g) (hy : Y ≤ allowance N θ)
    (hR : 0 ≤ R) (hu : R ≤ 2*H) (h : ℝ) :
    2*(g/N^10+g*Y)*((allowance N θ)^6*((N^θ)⁻¹*R/g)) +
      (Real.exp ((h+18)*A)*(Real.exp (36*A)*H))*Real.exp (-((h+62)*A)) ≤ 9*H := by
  let Q := allowance N θ
  have hn' := zero_lt_one.trans_le hn
  have hA := hn'.trans_le ha
  have hH : 0 ≤ H := by linarith only [hR,hu]
  have hQ : 1 ≤ Q := Real.one_le_rpow hn (by positivity)
  have he : Q^7 ≤ N^θ := by
    unfold Q allowance
    rw [←Real.rpow_mul_natCast hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast;linarith only [ht])
  have hw : g/N^10+g*Y ≤ 2*(g*Q) := by
    rw [two_mul]
    exact add_le_add ((div_le_self hg.le (one_le_pow₀ hn)).trans
      (le_mul_of_one_le_right hg.le hQ)) (mul_le_mul_of_nonneg_left hy hg.le)
  have hpos := zero_lt_one.trans_le hQ
  have hnθ := Real.rpow_pos_of_pos hn' θ
  have hl : 2*(g/N^10+g*Y)*(Q^6*((N^θ)⁻¹*R/g)) ≤ 8*H := by
    calc
      _ ≤ 2*(2*(g*Q))*(Q^6*((N^θ)⁻¹*R/g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity)
      _ = 4*(Q^7/N^θ)*R := by field_simp; ring
      _ ≤ 4*1*(2*H) := mul_le_mul
        (mul_le_mul_of_nonneg_left ((div_le_one hnθ).mpr he) (by norm_num)) hu hR (by norm_num)
      _ = 8*H := by ring
  have hr : (Real.exp ((h+18)*A)*(Real.exp (36*A)*H))*Real.exp (-((h+62)*A)) ≤ H := by
    rw [←mul_assoc,mul_right_comm _ H,←Real.exp_add,←Real.exp_add]
    refine mul_le_of_le_one_left hH (Real.exp_le_one_iff.mpr ?_)
    linarith only [hA]
  exact (add_le_add hl hr).trans_eq (by ring)

end Critical.Tangent.FreeSum
