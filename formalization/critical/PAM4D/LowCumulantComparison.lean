import PAM4D.RG

/-!
# Low-channel inequalities before continuation in the coupling

The covariance remainder has an exponentially decaying transport.
Only that remainder enters the complementary mean equation. The local
mean satisfies a backward estimate with no factor of the time horizon.
-/

open Filter MeasureTheory Set
open scoped Interval

noncomputable section

namespace PAM4D

/-- Derive the three improvements from the covariance and mean transport
inequalities. The constants match the order of choices in `low_channel_thresholds`. -/
theorem lowCumulant_three_improvements {C D S A₁ A₂ h T q : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hS : 0 ≤ S) (hA₂ : 0 ≤ A₂) (hh : 0 < h) (hT : 0 ≤ T)
    {x₁ x₂ y₁ y₂ a : ℝ → ℝ}
    (hy₂ : Continuous y₂)
    (hCov : ∀ t ∈ Icc 0 T, x₂ t ≤ C * (D * h + S * h ^ 2 * t))
    (hCovR : ∀ t ∈ Icc 0 T, y₂ t ≤ C * (D * h * Real.exp (-2 * t) +
      S * h ^ 2 * ∫ v in (0 : ℝ)..t, Real.exp (-2 * (t - v))))
    (hMeanR : ∀ t ∈ Icc 0 T, y₁ t ≤ C * (D * h + ∫ v in (0 : ℝ)..t, y₂ v + A₁ ^ 2 * h ^ 2))
    (hBack : ∀ t ∈ Icc 0 T, a t ≤ C / 2 * (A₂ * h + A₁ ^ 2 * h ^ 2))
    (hLocal : ∀ t ∈ Icc 0 T, x₁ t ≤ y₁ t + C * a t)
    (hBare : q ≤ D * h + a 0) :
    let K := 2 * C ^ 2
    (∀ t ∈ Icc 0 T, x₂ t / h ≤ C * D + C * S * (T * h)) ∧
    (∀ t ∈ Icc 0 T, x₁ t / h ≤ K * (D + A₂) + K * (A₁ ^ 2 * h + (S + A₁ ^ 2) * (T * h))) ∧
    q / h ≤ D + C / 2 * (A₂ + A₁ ^ 2 * h) := by
  let K := 2 * C ^ 2
  have hC₀ : 0 ≤ C := by linarith
  have hDecay : Continuous (fun t : ℝ ↦ Real.exp (-2 * t)) := by fun_prop
  have hKernel (t : ℝ) (ht : 0 ≤ t) : (∫ v in (0 : ℝ)..t, Real.exp (-2 * (t - v))) ≤ 1 / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun v ↦ Real.exp (-2 * v))]
    simp only [sub_self, sub_zero]
    simpa only [sub_zero] using exponential_kernel_mass (c := 2) (t := 0) (T := t) (by norm_num)
  have hy₂' (t : ℝ) (ht : t ∈ Icc 0 T) : y₂ t ≤ C * (D * h * Real.exp (-2 * t) + S * h ^ 2 / 2) := by
    refine (hCovR t ht).trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hC₀)
    exact (mul_le_mul_of_nonneg_left (hKernel t ht.1) (by positivity)).trans_eq (by ring)
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ v in (0 : ℝ)..t, y₂ v + A₁ ^ 2 * h ^ 2) ≤ C * D * h / 2 + (C * S / 2 + A₁ ^ 2) * t * h ^ 2 := by
    let A := C * D * h
    let B := (C * S / 2 + A₁ ^ 2) * h ^ 2
    have hPoint (v : ℝ) (hv : v ∈ Icc 0 t) : y₂ v + A₁ ^ 2 * h ^ 2 ≤ A * Real.exp (-2 * v) + B := by
      have h := hy₂' v ⟨hv.1, hv.2.trans ht.2⟩
      dsimp [A, B]
      linarith only [h]
    have hDec (t : ℝ) : (∫ v in (0 : ℝ)..t, Real.exp (-2 * v)) ≤ 1 / 2 := by
      simpa only [sub_zero] using exponential_kernel_mass (c := 2) (t := 0) (T := t) (by norm_num)
    calc
      _ ≤ ∫ v in (0 : ℝ)..t, A * Real.exp (-2 * v) + B := intervalIntegral.integral_mono_on ht.1
        ((hy₂.add continuous_const).intervalIntegrable _ _)
        (((continuous_const.mul hDecay).add continuous_const).intervalIntegrable _ _) hPoint
      _ = A * (∫ v in (0 : ℝ)..t, Real.exp (-2 * v)) + t * B := by
        rw [intervalIntegral.integral_add ((continuous_const.mul hDecay).intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
      _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left (hDec t) (by positivity)) _).trans_eq (by dsimp [A, B]; ring)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    apply (div_le_iff₀ hh).mpr
    refine (hCov t ht).trans ?_
    have ht' := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ C * S * h ^ 2 by positivity)
    nlinarith only [ht']
  · intro t ht
    apply (div_le_iff₀ hh).mpr
    change x₁ t ≤ (K * (D + A₂) + K * (A₁ ^ 2 * h + (S + A₁ ^ 2) * (T * h))) * h
    have h₁ := (hMeanR t ht).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hI t ht) _) hC₀)
    have h₂ := mul_le_mul_of_nonneg_left (hBack t ht) hC₀
    have hBoth := (hLocal t ht).trans (add_le_add h₁ h₂)
    have hBase : C * (D * h + C * D * h / 2) + C * (C / 2 * (A₂ * h)) ≤ K * (D + A₂) * h := by
      have hc : C + C ^ 2 / 2 ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hC₀ (sub_nonneg.mpr hC)]
      have hca : C ^ 2 / 2 ≤ K := by dsimp [K]; nlinarith only [sq_nonneg C]
      have hD' := mul_le_mul_of_nonneg_right hc (mul_nonneg hD hh.le)
      have hA' := mul_le_mul_of_nonneg_right hca (mul_nonneg hA₂ hh.le)
      nlinarith only [hD', hA']
    have hCoeff : C * (C * S / 2 + A₁ ^ 2) ≤ K * (S + A₁ ^ 2) := by
      have hc : C ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hC₀ (sub_nonneg.mpr hC), sq_nonneg C]
      have hS' := mul_le_mul_of_nonneg_right (show C ^ 2 / 2 ≤ K by dsimp [K]; nlinarith [sq_nonneg C]) hS
      have hA' := mul_le_mul_of_nonneg_right hc (sq_nonneg A₁)
      nlinarith only [hS', hA']
    have hHorizon := (mul_le_mul_of_nonneg_right hCoeff (mul_nonneg ht.1 (sq_nonneg h))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg h))
        (show 0 ≤ K * (S + A₁ ^ 2) by positivity))
    have hSquare := mul_le_mul_of_nonneg_right (show C ^ 2 / 2 ≤ K by dsimp [K]; nlinarith [sq_nonneg C])
      (show 0 ≤ A₁ ^ 2 * h ^ 2 by positivity)
    exact hBoth.trans (by nlinarith only [hBase, hHorizon, hSquare])
  · apply (div_le_iff₀ hh).mpr
    exact (hBare.trans (add_le_add_left (hBack 0 ⟨le_rfl, hT⟩) _)).trans_eq (by ring)

end PAM4D
