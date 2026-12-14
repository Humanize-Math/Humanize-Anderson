import FixedMass.ScaleResolvent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiation of the cutoff Green operator in operator norm. A
mode-independent mean-value estimate permits the passage from scalar
Fourier symbols to a bounded-operator derivative. -/

open Filter MeasureTheory PAM4D Set
open scoped Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem hasDerivAt_freeHeatSymbol (x t : ℝ) :
    HasDerivAt (fun s ↦ freeHeatSymbol s x) (-x * freeHeatSymbol t x) t := by
  have h := (((hasDerivAt_id t).neg).mul_const x).exp
  simpa [freeHeatSymbol, mul_comm] using h

private theorem heat_decay_product_bound {x t a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hat : a ≤ t) :
    ‖-x * freeHeatSymbol t x‖ ≤ a⁻¹ := by
  have ht := ha.trans_le hat
  rw [norm_mul, norm_neg, Real.norm_of_nonneg hx,
    Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le, freeHeatSymbol, neg_mul, Real.exp_neg]
  calc
    x * (Real.exp (t * x))⁻¹ ≤ t⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) ht]
      linarith only [Real.add_one_le_exp (t * x)]
    _ ≤ a⁻¹ := inv_anti₀ ha hat

private theorem heatSymbol_norm_sub_le {x a b c : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
    (hb : a ≤ b) (hc : a ≤ c) :
    ‖freeHeatSymbol b x - freeHeatSymbol c x‖ ≤ a⁻¹ * ‖b - c‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ freeHeatSymbol t x) (f' := fun t ↦ -x * freeHeatSymbol t x)
    (fun s _ ↦ (hasDerivAt_freeHeatSymbol x s).hasDerivWithinAt)
    (fun _ hs ↦ heat_decay_product_bound hx ha hs) (convex_Ici a) hc hb

private theorem exists_cutoff_slope {x a b : ℝ} (hx : 0 < x) (hab : a < b) :
    ∃ c ∈ Ioo a b, slope (fun t ↦ cutoffGreenSymbol t x) a b = freeHeatSymbol c x := by
  have hd (t : ℝ) := hasDerivAt_cutoffGreenSymbol (τ := t) hx
  obtain ⟨c, hmem, hc⟩ := exists_deriv_eq_slope' (f := fun t ↦ cutoffGreenSymbol t x) hab
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
  exact ⟨c, hmem, hc.symm.trans (hd c).deriv⟩

private theorem cutoff_slope_bound {x s t : ℝ} (hx : 0 < x) (hs : 0 < s) (ht : s / 2 ≤ t)
    (hne : t ≠ s) :
    ‖slope (fun u ↦ cutoffGreenSymbol u x) s t - freeHeatSymbol s x‖ ≤
      (s / 2)⁻¹ * ‖t - s‖ := by
  have hhalf : 0 < s / 2 := half_pos hs
  have hss : s / 2 ≤ s := (half_lt_self hs).le
  rcases lt_or_gt_of_ne hne with hts | hst
  · obtain ⟨c, hc, hSlope⟩ := exists_cutoff_slope hx hts
    rw [slope_comm _ s t, hSlope]
    refine (heatSymbol_norm_sub_le hx.le hhalf (ht.trans hc.1.le) hss).trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hhalf.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hc.2.le),
      abs_of_nonpos (sub_nonpos.mpr hts.le)]
    linarith [hc.1]
  · obtain ⟨c, hc, hSlope⟩ := exists_cutoff_slope hx hst
    rw [hSlope]
    refine (heatSymbol_norm_sub_le hx.le hhalf (hss.trans hc.1.le) hss).trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hhalf.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc.1.le),
      abs_of_nonneg (sub_nonneg.mpr hst.le)]
    linarith [hc.2]

private theorem norm_le_of_fourier_repr (T : UnitTorusOperator) (a : Grid 4 → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
    (hT : ∀ f : UnitTorusL2, ∀ k,
      (torusOperatorFourierBasis 1).repr (T f) k = a k * (torusOperatorFourierBasis 1).repr f k) :
    ‖T‖ ≤ C := by
  have hEq : T = torusFourierMultiplier a hC ha := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [hT, torusFourierMultiplier_repr]
  rw [hEq]
  exact torusFourierMultiplier_norm_le _ _ _

def cutoffGreenPath (m : ℝ) (hm : 0 < m) (t : ℝ) : UnitTorusOperator :=
  if ht : 0 < t then cutoffGreen m t hm ht else 0

theorem cutoffGreenPath_of_pos {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    cutoffGreenPath m hm t = cutoffGreen m t hm ht := dif_pos ht

theorem cutoffGreenPath_slope_bound {m s t : ℝ} (hm : 0 < m) (hs : 0 < s)
    (ht : s / 2 ≤ t) (hne : t ≠ s) :
    ‖slope (cutoffGreenPath m hm) s t - massiveHeat m s hs‖ ≤ (s / 2)⁻¹ * ‖t - s‖ := by
  have ht' := (half_pos hs).trans_le ht
  let a (k : Grid 4) : ℂ :=
    (slope (fun u ↦ cutoffGreenSymbol u (massiveFrequency m k)) s t -
      freeHeatSymbol s (massiveFrequency m k) : ℝ)
  apply norm_le_of_fourier_repr _ a (mul_nonneg (inv_nonneg.mpr (half_pos hs).le) (norm_nonneg _))
  · intro k
    dsimp only [a]
    rw [Complex.norm_real]
    exact cutoff_slope_bound (massiveFrequency_pos hm k) hs ht hne
  · intro f k
    simp only [slope_def_module, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ← Complex.coe_smul, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, cutoffGreenPath_of_pos hm ht', cutoffGreenPath_of_pos hm hs,
      cutoffGreen_repr, massiveHeat_repr, a, Complex.ofReal_sub, Complex.ofReal_mul]
    ring

/-- In the bounded operator norm, (\partial_\tau K_\tau=P_\tau). -/
theorem hasDerivAt_cutoffGreenPath {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    HasDerivAt (cutoffGreenPath m hm) (massiveHeat m s hs) s := by
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff,
    tendsto_zero_iff_norm_tendsto_zero]
  have h₀ : ∀ᶠ t : ℝ in 𝓝 s, s / 2 ≤ t := Ici_mem_nhds (half_lt_self hs)
  have h₁ : ∀ᶠ t : ℝ in 𝓝[≠] s, s / 2 ≤ t := h₀.filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ t : ℝ in 𝓝[≠] s, t ≠ s := self_mem_nhdsWithin
  have hUpper : Tendsto (fun t : ℝ ↦ (s / 2)⁻¹ * ‖t - s‖) (𝓝[≠] s) (𝓝 0) := by
    have h : Continuous (fun t : ℝ ↦ (s / 2)⁻¹ * ‖t - s‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    have hc : ContinuousAt (fun t : ℝ ↦ (s / 2)⁻¹ * ‖t - s‖) s := h.continuousAt
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h₁, h₂] with t ht hne
  exact cutoffGreenPath_slope_bound hm hs ht hne

def massiveHeatPath (m t : ℝ) : UnitTorusOperator :=
  if ht : 0 < t then massiveHeat m t ht else 0

theorem massiveHeatPath_of_pos {m t : ℝ} (ht : 0 < t) : massiveHeatPath m t = massiveHeat m t ht := dif_pos ht

theorem norm_massiveHeatPath_sub_le {m a b c : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : a ≤ b) (hc : a ≤ c) :
    ‖massiveHeatPath m b - massiveHeatPath m c‖ ≤ a⁻¹ * ‖b - c‖ := by
  let s (k : Grid 4) : ℂ := (freeHeatSymbol b (massiveFrequency m k) - freeHeatSymbol c (massiveFrequency m k) : ℝ)
  refine norm_le_of_fourier_repr _ s (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg _)) ?_ ?_
  · intro k
    rw [show ‖s k‖ = ‖freeHeatSymbol b (massiveFrequency m k) - freeHeatSymbol c (massiveFrequency m k)‖ from Complex.norm_real _]
    exact heatSymbol_norm_sub_le (massiveFrequency_pos hm k).le ha hb hc
  · intro f k
    simp only [massiveHeatPath_of_pos (ha.trans_le hb),massiveHeatPath_of_pos (ha.trans_le hc),ContinuousLinearMap.sub_apply,
      map_sub,lp.coeFn_sub,Pi.sub_apply,massiveHeat_repr,s,Complex.ofReal_sub,sub_mul]

theorem continuousOn_massiveHeatPath {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    ContinuousOn (massiveHeatPath m) (Ici a) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨a * ε,mul_pos ha hε,?_⟩
  intro u hu hU
  rw [dist_eq_norm] at hU ⊢
  refine (norm_massiveHeatPath_sub_le hm ha hu ht).trans_lt ?_
  rwa [inv_mul_lt_iff₀ ha]

theorem cutoffGreenPath_sub_eq_integral {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) :
    cutoffGreenPath m hm b - cutoffGreenPath m hm a = ∫ t in a..b, massiveHeatPath m t := by
  symm
  have hCont : ContinuousOn (massiveHeatPath m) (Icc a b) :=
    (continuousOn_massiveHeatPath hm ha).mono Icc_subset_Ici_self
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hCont.intervalIntegrable_of_Icc hab)
  rw [uIcc_of_le hab]
  intro t ht
  have ht₀ := ha.trans_le ht.1
  rw [massiveHeatPath_of_pos ht₀]
  exact hasDerivAt_cutoffGreenPath hm ht₀

private theorem time_div_le_cutoffGreenSymbol {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    t / (1 + t * x) ≤ cutoffGreenSymbol t x := by
  have h₁ : 0 < 1 + t * x := by positivity
  have hExp : 1 + t * x ≤ Real.exp (t * x) := by
    simpa [add_comm] using Real.add_one_le_exp (t * x)
  have h := inv_anti₀ h₁ hExp
  rw [cutoffGreenSymbol, freeHeatSymbol, neg_mul, Real.exp_neg, le_div_iff₀ hx]
  calc
    t / (1 + t * x) * x = 1 - (1 + t * x)⁻¹ := by field_simp
    _ ≤ 1 - (Real.exp (t * x))⁻¹ := sub_le_sub_left h _

private theorem heatSymbol_le_four_div_sq {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 4 / (1 + s) ^ 2 := by
  have h₁ : 1 + s ≤ 2 * Real.exp (s / 2) := by
    linarith only [Real.add_one_le_exp (s / 2)]
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + s) h₁ 2
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, show s / 2 + s / 2 = s by ring] at h₂
  rw [Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos (by linarith : 0 < 1 + s)), one_mul]
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using h₂

theorem correction_derivative_bound {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ‖-freeHeatSymbol t x / (cutoffGreenSymbol t x) ^ 2‖ ≤ 4 / t ^ 2 := by
  have hk := cutoffGreenSymbol_pos ht hx
  rw [norm_div, norm_neg, Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,
    Real.norm_of_nonneg (sq_nonneg _), div_le_iff₀ (sq_pos_of_pos hk)]
  calc
    freeHeatSymbol t x ≤ 4 / (1 + t * x) ^ 2 := by
      rw [freeHeatSymbol, neg_mul]
      exact heatSymbol_le_four_div_sq (mul_nonneg ht.le hx.le)
    _ = (4 / t ^ 2) * (t / (1 + t * x)) ^ 2 := by
      field_simp
    _ ≤ (4 / t ^ 2) * cutoffGreenSymbol t x ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (time_div_le_cutoffGreenSymbol hx ht) 2)
        (by positivity)

theorem correctionSymbol_norm_sub_le {x a b c : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hb : a ≤ b) (hc : a ≤ c) :
    ‖correctionSymbol b x - correctionSymbol c x‖ ≤ (4 / a ^ 2) * ‖b - c‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ correctionSymbol t x)
    (f' := fun t ↦ -freeHeatSymbol t x / cutoffGreenSymbol t x ^ 2) _ _ (convex_Ici a) hc hb
  · intro t ht
    exact (hasDerivAt_correctionSymbol hx (ha.trans_le ht)).hasDerivWithinAt
  · intro t ht
    exact (correction_derivative_bound hx (ha.trans_le ht)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le ht 2))

/-- Quantitative norm continuity of the free correction on every
positive cutoff interval, including between two screening scales. -/
theorem freeCorrection_norm_sub_le {m a b c : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hb : a ≤ b) (hc : a ≤ c) :
    ‖freeCorrection m b hm (ha.trans_le hb) - freeCorrection m c hm (ha.trans_le hc)‖ ≤
      (4 / a ^ 2) * ‖b - c‖ := by
  let d (k : Grid 4) : ℂ :=
    (correctionSymbol b (massiveFrequency m k) - correctionSymbol c (massiveFrequency m k) : ℝ)
  apply norm_le_of_fourier_repr _ d (mul_nonneg (by positivity) (norm_nonneg _))
  · intro k
    dsimp only [d]
    rw [Complex.norm_real]
    exact correctionSymbol_norm_sub_le (massiveFrequency_pos hm k) ha hb hc
  · intro f k
    simp only [ContinuousLinearMap.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      freeCorrection_repr, d, Complex.ofReal_sub, sub_mul]

end FixedMass
