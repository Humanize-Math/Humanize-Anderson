import PaperAlignment.ShapeChordSignedFourth

/-! Scale bookkeeping for the first signed response. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
set_option maxHeartbeats 320000

theorem signed_fourth_scale {x σ g D : ℝ} (hx : 1 ≤ x) (hs : 0 < σ)
    (hi : 1 ≤ 2*g*x^50) :
    let R := x^(-127:ℤ)/σ^2
    20480*((R+R+R)*σ^4) + g^2*(σ^2*(D/x^2)) ≤
      σ^2*(g^2*((D+245760)/x^2)) := by
  intro R
  have hp := zero_lt_one.trans_le hx
  have he : x^(-127:ℤ) ≤ 4*g^2/x^2 := by
    refine (zpow_le_zpow_right₀ hx (by decide : (-127:ℤ) ≤ -102)).trans ?_
    have h₀ : 1 ≤ 4*g^2*x^100 := by
      exact (one_le_pow₀ hi (n:=2)).trans_eq (by ring)
    rw [show (-102:ℤ) = -((102:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    exact h₀.trans_eq (by field_simp;ring)
  have hr : (R+R+R)*σ^4 = 3*x^(-127:ℤ)*σ^2 := by
    unfold R
    field_simp
    ring
  rw [hr]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg σ)) (by norm_num : (0:ℝ) ≤ 20480))
    le_rfl).trans_eq (by ring)

end Critical.Shield.Method.Vary.ShapeGauges
end