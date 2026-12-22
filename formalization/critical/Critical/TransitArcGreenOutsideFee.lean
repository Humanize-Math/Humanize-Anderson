import Critical.TransitArcGreenAbsorb
noncomputable section
namespace Critical.Tangent.FreeSum
set_option maxHeartbeats 480000
variable {N θ A g Y R H M κ r d : ℝ}

theorem outside_exponents (hn : 64 ≤ N) (ha : N ≤ A) (hm : M ≤ A)
    (hκ : 0 < κ) (hw : 24 ≤ κ*M) (hr : 0 < r) (hd : M*Real.log N*r < d) :
    let T := if d ≤ A^2*r then N^(-14:ℝ) else Real.exp (-17*A)
    16*Real.exp (-κ*(d/r)) ≤ T ∧ 16*Real.exp (-18*A) ≤ T := by
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  have hA := hp.trans_le ha
  have hl := Real.log_nonneg hn'
  have he : 16*Real.exp (-18*A) ≤ Real.exp (-17*A) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show 16 ≤ Real.exp A by linarith only [hn,ha,Real.add_one_le_exp A]) (Real.exp_pos _).le) ?_
    rw [←Real.exp_add]
    exact le_of_eq (by ring_nf)
  dsimp only
  split
  · rw [Real.rpow_def_of_pos hp]
    have hn₁ : Real.log N ≤ A := (Real.log_le_sub_one_of_pos hp).trans (by linarith only [ha])
    have h₁ := mul_le_mul_of_nonneg_right hw hl
    have h₂ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hr).mpr hd).le hκ.le
    constructor
    · refine (mul_le_mul_of_nonneg_right (show 16 ≤ Real.exp (Real.log N) by
        rw [Real.exp_log hp]; linarith only [hn]) (Real.exp_pos _).le).trans ?_
      rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [h₁,h₂,hl]
    exact he.trans (Real.exp_le_exp.mpr (by linarith only [hn₁,hA]))
  rename_i h
  have h₁ : 24 ≤ κ*A := hw.trans (mul_le_mul_of_nonneg_left hm hκ.le)
  have h₂ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hr).mpr (lt_of_not_ge h)).le hκ.le
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -κ*(d/r) ≤ -18*A by
    linarith only [mul_le_mul_of_nonneg_right h₁ hA.le,h₂,hA])) (by norm_num : (0:ℝ) ≤ 16)) he,he⟩

theorem outside_fee (hn : 64 ≤ N) (ha : N ≤ A) (hm : M ≤ A)
    (hκ : 0 < κ) (hw : 24 ≤ κ*M) (hr : 0 < r) (hd : M*Real.log N*r < d)
    (ht : 0 ≤ θ) (hg : 0 < g) (hy : Y ≤ allowance N θ)
    (hR : 0 ≤ R) (hu : R ≤ 2*H) (h : ℝ) :
    let δ := Real.exp (-κ*(d/r))
    2*(g*δ/N^10+g*δ*Y)*((allowance N θ)^6*((N^θ)⁻¹*R/g)) +
      (Real.exp ((h+18)*A)*(Real.exp (26*A)*H))*Real.exp (-((h+62)*A)) ≤
      if d ≤ A^2*r then N^(-14:ℝ)*H else Real.exp (-17*A)*H := by
  intro δ
  have hH : 0 ≤ H := by linarith only [hu,hR]
  have h₁ := green_absorb (by linarith only [hn] : 1 ≤ N) ha ht hg hy hR hu h
  have h₂ := (le_add_of_nonneg_right (by positivity :
    0 ≤ (Real.exp ((h+18)*A)*(Real.exp (36*A)*H))*Real.exp (-((h+62)*A)))).trans h₁
  have hd' := Real.exp_pos (-κ*(d/r))
  have h₃ := mul_le_mul_of_nonneg_left h₂ hd'.le
  have he : (Real.exp ((h+18)*A)*(Real.exp (26*A)*H))*Real.exp (-((h+62)*A)) =
      Real.exp (-18*A)*H := by
    rw [←mul_assoc,mul_right_comm _ H,←Real.exp_add,←Real.exp_add]
    ring_nf
  obtain ⟨hx,hy'⟩ := outside_exponents hn ha hm hκ hw hr hd
  rw [he,←ite_mul]
  let T := if d ≤ A^2*r then N^(-14:ℝ) else Real.exp (-17*A)
  have hh : 9*δ + Real.exp (-18*A) ≤ T := by
    change 16*δ ≤ T at hx
    change 16*Real.exp (-18*A) ≤ T at hy'
    linarith only [hx,hy',show 0 < δ from hd']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hH)
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  calc
    _ = δ*(2*(g/N^10+g*Y)*((allowance N θ)^6*((N^θ)⁻¹*R/g))) := by ring
    _ ≤ δ*(9*H) := h₃
    _ = _ := by ring

end Critical.Tangent.FreeSum
