import FixedMass.GaussianContour
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Vertical contour integration for locally Lipschitz real-axis
decision weights, with almost-everywhere derivatives. -/

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

noncomputable section
namespace FixedMass

/-- Fundamental theorem for a Lipschitz function on an interval, using
the almost-everywhere derivative. -/
theorem interval_integral_eq_sub_of_ae_deriv_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    {K : ℝ≥0} (hLip : LipschitzOnWith K g (Icc (a - 1) (b + 1)))
    (hg' : ∀ᵐ t : ℝ, HasDerivAt g (g' t) t) :
    (∫ t in a..b, g' t) = g b - g a := by
  let D (u t : ℝ) : E := u⁻¹ • (g (t + u) - g t)
  have hD (u : ℝ) : Continuous (D u) :=
    ((hg.comp (continuous_id.add continuous_const)).sub hg).const_smul _
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  have hInt : Tendsto (fun u ↦ ∫ t, D u t ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, g' t ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (K : ℝ))
    · exact Eventually.of_forall fun u ↦ (hD u).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc : MeasurableSet (Ioc a b))] with t ht
      have ht₀ : t ∈ Icc (a - 1) (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht₁ : t + u ∈ Icc (a - 1) (b + 1) :=
        ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩
      have h := hLip.dist_le_mul _ ht₁ _ ht₀
      rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hu.1] at h
      change ‖u⁻¹ • (g (t + u) - g t)‖ ≤ (K : ℝ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu.1)]
      calc
        _ ≤ u⁻¹ * ((K : ℝ) * u) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hu.1.le)
        _ = _ := by rw [mul_left_comm, inv_mul_cancel₀ hu.1.ne', mul_one]
    · exact integrable_const _
    · exact (ae_restrict_of_ae hg').mono fun t ht ↦ by
        simpa [D] using ht.tendsto_slope_zero_right
  let G (x : ℝ) : E := ∫ t in a..x, g t
  have hPrimitive (x : ℝ) : HasDerivAt G (g x) x :=
    (hg.integral_hasStrictDerivAt a x).hasDerivAt
  have hG (x y : ℝ) : (∫ t in x..y, g t) = G y - G x := by
    apply eq_sub_of_add_eq'
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a x) (hg.intervalIntegrable x y)
  have hShift (u : ℝ) :
      (∫ t, D u t ∂ν) = u⁻¹ • (G (b + u) - G b) - u⁻¹ • (G (a + u) - G a) := by
    rw [← intervalIntegral.integral_of_le hab, show D u =
      (fun t ↦ u⁻¹ • (g (t + u) - g t)) by rfl, intervalIntegral.integral_smul]
    have hTranslated : Continuous (fun t ↦ g (t + u)) :=
      hg.comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_sub (hTranslated.intervalIntegrable a b)
      (hg.intervalIntegrable a b), intervalIntegral.integral_comp_add_right,
      hG (a + u) (b + u), hG a b]
    simp only [smul_sub]
    abel
  have hEnd := (hPrimitive b).tendsto_slope_zero_right.sub
    (hPrimitive a).tendsto_slope_zero_right
  rw [show (∫ t, g' t ∂ν) = (∫ t in a..b, g' t) from
    (intervalIntegral.integral_of_le hab).symm] at hInt
  exact tendsto_nhds_unique hInt (hEnd.congr fun u ↦ (hShift u).symm)

/-- Integration by parts with a locally Lipschitz complex weight and
its derivative specified almost everywhere. -/
theorem integral_mul_aeDeriv_eq_neg {w w' f f' : ℝ → ℂ}
    (hw : Continuous w) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hw' : ∀ᵐ t : ℝ, HasDerivAt w (w' t) t)
    (hLip : ∀ a b : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ w t * f t) (Icc a b))
    (hL : Integrable (fun t ↦ w' t * f t))
    (hR : Integrable (fun t ↦ w t * f' t))
    (hMax : Tendsto (fun t ↦ w t * f t) atTop (𝓝 0))
    (hMin : Tendsto (fun t ↦ w t * f t) atBot (𝓝 0)) :
    (∫ t, w t * f' t) = -∫ t, w' t * f t := by
  have hS : Integrable (fun t ↦ w' t * f t + w t * f' t) := hL.add hR
  have hDeriv : ∀ᵐ t : ℝ, HasDerivAt (fun x ↦ w x * f x)
      (w' t * f t + w t * f' t) t :=
    hw'.mono fun t ht ↦ ht.mul (hf t)
  have hCont : Continuous (fun t ↦ w t * f t) :=
    hw.mul (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt)
  have hEq : ∀ᶠ u : ℝ in atTop,
      (∫ t in -u..u, w' t * f t + w t * f' t) = w u * f u - w (-u) * f (-u) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    obtain ⟨K, hK⟩ := hLip (-u - 1) (u + 1)
    exact interval_integral_eq_sub_of_ae_deriv_lipschitz (by linarith) hCont hK hDeriv
  have hT := intervalIntegral_tendsto_integral hS tendsto_neg_atTop_atBot tendsto_id
  have hZero : Tendsto (fun u : ℝ ↦ ∫ t in -u..u, w' t * f t + w t * f' t) atTop (𝓝 0) := by
    have h := hMax.sub (hMin.comp tendsto_neg_atTop_atBot)
    rw [sub_zero] at h
    exact h.congr' (hEq.mono fun _ he ↦ he.symm)
  have h := tendsto_nhds_unique hT hZero
  rw [integral_add hL hR] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Shift the analytic factor while leaving the locally Lipschitz
weight on the real axis. The weight derivative is needed only
almost everywhere. -/
theorem gaussian_vertical_weight_identity_of_aeDeriv (w w' : ℝ → ℂ)
    (F H : ℝ → ℝ → ℂ)
    (hw : Continuous w) (hw' : ∀ᵐ t : ℝ, HasDerivAt w (w' t) t)
    (hLip : ∀ y ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t ↦ w t * F t y) (Icc a b))
    (hX : ∀ t y, y ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun x ↦ F x y) (H t y) t)
    (hY : ∀ t y, y ∈ Icc (0 : ℝ) 1 → HasDerivAt (F t) (Complex.I * H t y) y)
    (hYint : ∀ t, IntervalIntegrable (fun y ↦ Complex.I * H t y) volume 0 1)
    (hR : ∀ y ∈ Icc (0 : ℝ) 1, Integrable (fun t ↦ w t * H t y))
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, Integrable (fun t ↦ w' t * F t y))
    (hMax : ∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ w t * F t y) atTop (𝓝 0))
    (hMin : ∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ w t * F t y) atBot (𝓝 0))
    (hProd : Integrable (fun z : ℝ × ℝ ↦ w z.1 * H z.1 z.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioc 0 1))))
    (h₀ : Integrable (fun t ↦ w t * F t 0)) (h₁ : Integrable (fun t ↦ w t * F t 1)) :
    (∫ t, w t * F t 0) = (∫ t, w t * F t 1) +
      Complex.I * ∫ y in Ioc (0 : ℝ) 1, ∫ t, w' t * F t y := by
  let v : Measure ℝ := volume.restrict (Ioc 0 1)
  have hV (t : ℝ) :
      w t * F t 1 - w t * F t 0 = Complex.I * ∫ y, w t * H t y ∂v := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hY t y (by simpa only [uIcc_of_le zero_le_one] using hy)) (hYint t)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul] at h
    rw [integral_const_mul, ← mul_sub, ← h]
    ring
  have hInt : (∫ t, w t * F t 1) - (∫ t, w t * F t 0) =
      Complex.I * ∫ y, (∫ t, w t * H t y) ∂v := by
    rw [← integral_sub h₁ h₀]
    simp only [hV]
    rw [integral_const_mul]
    congr 1
    exact integral_integral_swap hProd
  have hA : (∫ y, (∫ t, w t * H t y) ∂v) = -∫ y, (∫ t, w' t * F t y) ∂v := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with y hy
    have h := mem_Icc_of_Ioc hy
    exact integral_mul_aeDeriv_eq_neg hw (fun t ↦ hX t y h) hw'
      (hLip y h) (hL y h) (hR y h) (hMax y h) (hMin y h)
  rw [hA, mul_neg] at hInt
  have h := congrArg Neg.neg hInt
  rw [neg_sub, neg_neg] at h
  exact sub_eq_iff_eq_add'.mp h

end FixedMass
