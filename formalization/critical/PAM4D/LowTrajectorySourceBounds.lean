import PAM4D.LowCumulantComparison

/-! Conversion of the actual Wilson Volterra sources into uniform low-channel bounds. -/

open Set
open scoped Interval

noncomputable section
namespace PAM4D

theorem lowTrajectorySourceBounds {T h A₁ A₂ D₃ D C Cx Cy Cm C₀x C₀y C₀m : ℝ}
    (hT : 0 ≤ T) (hh : 0 < h) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hD₃ : 0 ≤ D₃) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy) (hCm : 0 ≤ Cm)
    (hC₀x : 0 ≤ C₀x) (hC₀y : 0 ≤ C₀y) (hC₀m : 0 ≤ C₀m)
    (hCx' : Cx ≤ C) (hCy' : Cy ≤ C) (hCm' : Cm ≤ C) (hC₀x' : C₀x ≤ C)
    (hC₀y' : C₀y ≤ C) (hC₀m' : C₀m ≤ C)
    {x₁ x₂ x₃ y₁ y₂ : ℝ → ℝ} (hx₁ : Continuous x₁) (hx₂ : Continuous x₂) (hx₃ : Continuous x₃)
    (hy₂ : Continuous y₂) (h₁ : ∀ t ∈ Icc 0 T, 0 ≤ x₁ t ∧ x₁ t ≤ A₁ * h)
    (h₂ : ∀ t ∈ Icc 0 T, 0 ≤ x₂ t ∧ x₂ t ≤ A₂ * h)
    (h₃ : ∀ t ∈ Icc 0 T, x₃ t ≤ D₃ * h ^ 2) (hy₂₀ : ∀ t ∈ Icc 0 T, 0 ≤ y₂ t)
    (hUV : x₂ 0 ≤ D * h ∧ y₂ 0 ≤ D * h ∧ y₁ 0 ≤ D * h)
    (hCov : ∀ t ∈ Icc 0 T, x₂ t ≤ C₀x * x₂ 0 +
      ∫ s in (0 : ℝ)..t, Cx * (2 * x₃ (t - s) + 4 * (x₁ (t - s) * x₂ (t - s))))
    (hCovR : ∀ t ∈ Icc 0 T, y₂ t ≤ C₀y * Real.exp (-2*t) * y₂ 0 +
      ∫ s in (0 : ℝ)..t, Cy * Real.exp (-2*s) * (2 * x₃ (t - s) + 4 * (x₁ (t - s) * x₂ (t - s))))
    (hMeanR : ∀ t ∈ Icc 0 T, y₁ t ≤ C₀m * y₁ 0 + ∫ s in (0 : ℝ)..t, Cm * (y₂ s + x₁ s ^ 2)) :
    let S := 2 * D₃ + 4 * (A₁ * A₂)
    (∀ t ∈ Icc 0 T, x₂ t ≤ C * (D * h + S * h ^ 2 * t)) ∧
    (∀ t ∈ Icc 0 T, y₂ t ≤ C * (D * h * Real.exp (-2 * t) +
      S * h ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-2 * (t - s)))) ∧
    (∀ t ∈ Icc 0 T, y₁ t ≤ C * (D * h + ∫ s in (0 : ℝ)..t, y₂ s + A₁ ^ 2 * h ^ 2)) := by
  intro S
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hInt (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 t) :
      2 * x₃ (t - s) + 4 * (x₁ (t - s) * x₂ (t - s)) ≤ S * h ^ 2 := by
    have hv : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans ht.2⟩
    have hProd := mul_le_mul (h₁ _ hv).2 (h₂ _ hv).2 (h₂ _ hv).1 (mul_nonneg hA₁ hh.le)
    dsimp only [S]
    nlinarith only [h₃ _ hv, hProd]
  have hSrc (t : ℝ) : Continuous (fun s ↦ 2 * x₃ (t - s) + 4 * (x₁ (t - s) * x₂ (t - s))) := by
    have hsub : Continuous (fun s : ℝ ↦ t - s) := continuous_const.sub continuous_id
    exact (continuous_const.mul (hx₃.comp hsub)).add (continuous_const.mul ((hx₁.comp hsub).mul (hx₂.comp hsub)))
  have hExp : Continuous (fun s : ℝ ↦ Real.exp (-2*s)) := by fun_prop
  have hInit (B b d : ℝ) (hB : 0 ≤ B) (hBC : B ≤ C) (hb : b ≤ d) (hd : 0 ≤ d) : B * b ≤ C * d :=
    (mul_le_mul_of_nonneg_left hb hB).trans (mul_le_mul_of_nonneg_right hBC hd)
  have hH : 0 ≤ S * h ^ 2 := mul_nonneg hS (sq_nonneg h)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hI : (∫ s in (0 : ℝ)..t, Cx * (2 * x₃ (t - s) + 4 * (x₁ (t - s) * x₂ (t - s)))) ≤
        ∫ _s in (0 : ℝ)..t, C * (S * h ^ 2) := by
      apply intervalIntegral.integral_mono_on ht.1 ((continuous_const.mul (hSrc t)).intervalIntegrable _ _)
        intervalIntegrable_const
      exact fun s hs ↦ hInit Cx _ _ hCx hCx' (hInt t ht s hs) hH
    refine (hCov t ht).trans ((add_le_add (hInit C₀x _ _ hC₀x hC₀x' hUV.1 (mul_nonneg hD hh.le)) hI).trans_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · intro t ht
    have hI : (∫ s in (0 : ℝ)..t, Cy * Real.exp (-2*s) * (2 * x₃ (t - s) + 4 * (x₁ (t - s) * x₂ (t - s)))) ≤
        ∫ s in (0 : ℝ)..t, (C * (S * h ^ 2)) * Real.exp (-2*s) := by
      apply intervalIntegral.integral_mono_on ht.1 (((continuous_const.mul hExp).mul (hSrc t)).intervalIntegrable _ _)
        ((continuous_const.mul hExp).intervalIntegrable _ _)
      intro s hs
      calc
        _ = (Cy * (2 * x₃ (t - s) + 4 * (x₁ (t - s) * x₂ (t - s)))) * Real.exp (-2*s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hInit Cy _ _ hCy hCy' (hInt t ht s hs) hH) (Real.exp_pos _).le
    have hUV' : C₀y * Real.exp (-2*t) * y₂ 0 ≤ C * Real.exp (-2*t) * (D*h) := by
      calc
        _ = (C₀y * y₂ 0) * Real.exp (-2*t) := by ring
        _ ≤ (C * (D*h)) * Real.exp (-2*t) := mul_le_mul_of_nonneg_right
          (hInit C₀y _ _ hC₀y hC₀y' hUV.2.1 (mul_nonneg hD hh.le)) (Real.exp_pos _).le
        _ = _ := by ring
    refine (hCovR t ht).trans ((add_le_add hUV' hI).trans_eq ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (f := fun s ↦ Real.exp (-2*s)),
      sub_self, sub_zero]
    ring
  · intro t ht
    have hI : (∫ s in (0 : ℝ)..t, Cm * (y₂ s + x₁ s ^ 2)) ≤
        ∫ s in (0 : ℝ)..t, C * (y₂ s + A₁ ^ 2 * h ^ 2) := by
      apply intervalIntegral.integral_mono_on ht.1 ((continuous_const.mul (hy₂.add (hx₁.pow 2))).intervalIntegrable _ _)
        ((continuous_const.mul (hy₂.add continuous_const)).intervalIntegrable _ _)
      intro s hs
      have hv : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hPow := pow_le_pow_left₀ (h₁ s hv).1 (h₁ s hv).2 2
      rw [mul_pow] at hPow
      exact hInit Cm _ _ hCm hCm' (add_le_add_left hPow _) (add_nonneg (hy₂₀ s hv) (by positivity))
    refine (hMeanR t ht).trans ((add_le_add (hInit C₀m _ _ hC₀m hC₀m' hUV.2.2 (mul_nonneg hD hh.le)) hI).trans_eq ?_)
    rw [intervalIntegral.integral_const_mul, mul_add]

end PAM4D
