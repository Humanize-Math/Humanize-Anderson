import FixedMass.Activation

/-! The derivative estimate for the actual activation interpolation in
v9, §10.2. Near a flat end of the interpolation the derivative is
exponentially small. -/

open Set

noncomputable section
namespace FixedMass

private theorem activationProfile_deriv_zero_of_left {z : ℝ} (hz : z ≤ 0) :
    deriv activationProfile z = 0 := by
  have hSmooth : Differentiable ℝ activationProfile :=
    (activationProfile_contDiff (n := 1)).differentiable (by norm_num)
  have hConst : HasDerivWithinAt activationProfile 0 (Iic z) z :=
    ((hasDerivAt_const z (1 : ℝ)).hasDerivWithinAt).congr_of_mem
      (fun x hx ↦ activationProfile_eq_one (hx.trans hz)) (mem_Iic.mpr le_rfl)
  have hu := uniqueDiffOn_Iic z z (mem_Iic.mpr le_rfl)
  exact ((hSmooth z).hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hConst.derivWithin hu)

private theorem activationProfile_deriv_zero_of_right {z : ℝ} (hz : 1 ≤ z) :
    deriv activationProfile z = 0 := by
  have hSmooth : Differentiable ℝ activationProfile :=
    (activationProfile_contDiff (n := 1)).differentiable (by norm_num)
  have hConst : HasDerivWithinAt activationProfile 0 (Ici z) z :=
    ((hasDerivAt_const z (0 : ℝ)).hasDerivWithinAt).congr_of_mem
      (fun x hx ↦ activationProfile_eq_zero (hz.trans hx)) (mem_Ici.mpr le_rfl)
  have hu := uniqueDiffOn_Ici z z (mem_Ici.mpr le_rfl)
  exact ((hSmooth z).hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hConst.derivWithin hu)

private theorem activationProfile_reflect {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    activationProfile (1 - z) = 1 - activationProfile z := by
  have h : 1 - z ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩
  rw [activationProfile_interior h, activationProfile_interior hz, sub_sub_cancel]
  have hd : Real.exp (-(1 - z)⁻¹) + Real.exp (-z⁻¹) ≠ 0 := by positivity
  rw [add_comm (Real.exp (-z⁻¹))]
  field_simp

private theorem poly_exp_half (v : ℝ) (hv : 0 ≤ v) :
    v ^ 2 ≤ 16 * Real.exp (v / 2) := by
  have h : v / 4 ≤ Real.exp (v / 4) := by
    linarith only [Real.add_one_le_exp (v / 4)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ v / 4 by positivity) h 2
  rw [pow_two (Real.exp (v / 4)), ← Real.exp_add, show v / 4 + v / 4 = v / 2 by ring] at hsq
  nlinarith only [hsq]

private theorem activation_left_tail {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1 / 2) :
    |deriv activationProfile z| ≤
      32 * Real.exp 2 * Real.exp (-(z⁻¹ / 2)) := by
  have hl : 0 < 1 - z := by linarith
  have hm : z ∈ Ioo (0 : ℝ) 1 := ⟨hz, by linarith⟩
  have hLow : 1 - activationProfile z ≤ Real.exp (2 - z⁻¹) := by
    let a := Real.exp (-(1 - z)⁻¹)
    let b := Real.exp (-z⁻¹)
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 < b := Real.exp_pos _
    have hd : a + b ≠ 0 := (add_pos ha hb).ne'
    rw [activationProfile_interior hm]
    change 1 - a / (a + b) ≤ _
    calc
      _ = b / (a + b) := by field_simp
      _ ≤ b / a := div_le_div_of_nonneg_left hb.le ha (le_add_of_nonneg_right hb.le)
      _ = Real.exp ((1 - z)⁻¹ - z⁻¹) := by
        dsimp [a, b]
        rw [← Real.exp_sub]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (sub_le_sub_right
        ((inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) (show 1 / 2 ≤ 1 - z by linarith)).trans
          (by norm_num)) _)
  have hProd : activationProfile z * (1 - activationProfile z) ≤ Real.exp (2 - z⁻¹) :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (activationProfile_le_one z))
      (activationProfile_le_one z)).trans hLow
  have hInv : (1 - z)⁻¹ ≤ z⁻¹ := inv_anti₀ hz (by linarith)
  have hSum : z⁻¹ ^ 2 + (1 - z)⁻¹ ^ 2 ≤ 2 * z⁻¹ ^ 2 := by
    linarith only [pow_le_pow_left₀ (inv_nonneg.mpr hl.le) hInv 2]
  rw [activationProfile_deriv_abs hm]
  calc
    _ ≤ Real.exp (2 - z⁻¹) * (2 * z⁻¹ ^ 2) :=
      mul_le_mul hProd hSum (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
    _ ≤ Real.exp (2 - z⁻¹) * (2 * (16 * Real.exp (z⁻¹ / 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (poly_exp_half _ (inv_nonneg.mpr hz.le)) (by norm_num))
        (Real.exp_pos _).le
    _ = _ := by
      rw [show (2 : ℝ) * (16 * Real.exp (z⁻¹ / 2)) = 32 * Real.exp (z⁻¹ / 2) by ring,
        mul_left_comm, ← Real.exp_add, show 2 - z⁻¹ + z⁻¹ / 2 = 2 + -(z⁻¹ / 2) by ring,
        Real.exp_add]
      ring

theorem activationScore_bound {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hAL : 1 ≤ A * L) (z : ℝ) :
    |deriv activationProfile z| ≤ 8 * (A * L) ^ 2 *
        (activationProfile z * (1 - activationProfile z)) +
      32 * Real.exp 2 * Real.exp (-(A * L)) := by
  let η := (2 * (A * L))⁻¹
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hη_half : η ≤ 1 / 2 := by
    dsimp [η]
    calc
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hAL])
      _ = _ := by norm_num
  have hη_inv : η⁻¹ = 2 * (A * L) := inv_inv _
  have hProd := mul_nonneg (activationProfile_nonneg z)
    (sub_nonneg.mpr (activationProfile_le_one z))
  have hLast (x : ℝ) (hx : 0 < x) (hxe : x ≤ η) :
      32 * Real.exp 2 * Real.exp (-(x⁻¹ / 2)) ≤
        32 * Real.exp 2 * Real.exp (-(A * L)) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hh := inv_anti₀ hx hxe
    rw [hη_inv] at hh
    linarith only [hh]
  by_cases hz₀ : z ≤ 0
  · rw [activationProfile_deriv_zero_of_left hz₀, abs_zero]
    exact add_nonneg (mul_nonneg (by positivity) hProd) (by positivity)
  by_cases hz₁ : 1 ≤ z
  · rw [activationProfile_deriv_zero_of_right hz₁, abs_zero]
    exact add_nonneg (mul_nonneg (by positivity) hProd) (by positivity)
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hz₀, lt_of_not_ge hz₁⟩
  by_cases hLeft : z ≤ η
  · exact ((activation_left_tail hz.1 (hLeft.trans hη_half)).trans (hLast z hz.1 hLeft)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) hProd))
  by_cases hRight : 1 - z ≤ η
  · have hReflect : 1 - z ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩
    have heq : |deriv activationProfile z| = |deriv activationProfile (1 - z)| := by
      rw [activationProfile_deriv_abs hz, activationProfile_deriv_abs hReflect,
        activationProfile_reflect hz, sub_sub_cancel, sub_sub_cancel]
      ring
    rw [heq]
    exact ((activation_left_tail hReflect.1 (hRight.trans hη_half)).trans
      (hLast (1 - z) hReflect.1 hRight)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) hProd))
  have hMid := activationProfile_deriv_middle hη (lt_of_not_ge hLeft).le
    (show z ≤ 1 - η by linarith [lt_of_not_ge hRight])
  rw [hη_inv, show 2 * (2 * (A * L)) ^ 2 = 8 * (A * L) ^ 2 by ring] at hMid
  exact hMid.trans (le_add_of_nonneg_right (by positivity))

/-- The derivative vanishes even at the endpoints of the flat parts
of the activation interpolation. -/
theorem activationProfile_deriv_zero_of_not_mem {z : ℝ}
    (hz : z ∉ Ioo (0 : ℝ) 1) : deriv activationProfile z = 0 := by
  by_cases h : z ≤ 0
  · exact activationProfile_deriv_zero_of_left h
  · exact activationProfile_deriv_zero_of_right
      (le_of_not_gt fun h' ↦ hz ⟨lt_of_not_ge h, h'⟩)

end FixedMass
