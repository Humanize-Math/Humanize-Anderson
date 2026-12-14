import FixedMass.MarkedKernelForm
import FixedMass.ScreeningRayleigh
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation along the inserted interpolation intervals in
v9, §9.1, with the selected potential held fixed. -/

open Filter MeasureTheory PAM4D
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]

theorem effective_potential_screening_derivative (K U M : A) (v : ℝ)
    (hInv : IsUnit (1 - (U - v • M) * K)) :
    let W := U - v • M
    HasDerivAt (fun t ↦ effectivePotential K (U - t • M))
      (-(Ring.inverse (1 - W * K) * M * (1 + K * effectivePotential K W))) v := by
  let W := U - v • M
  let B := Ring.inverse (1 - W * K)
  have hW : HasDerivAt (fun t : ℝ ↦ U - t • M) (-M) v := by
    convert (hasDerivAt_const v U).sub ((hasDerivAt_id v).smul (hasDerivAt_const v M)) using 1
    simp
  have hInside : HasDerivAt (fun t ↦ 1 - (U - t • M) * K) (M * K) v := by
    simpa only [zero_sub, neg_mul, neg_neg] using
      (hasDerivAt_const v (1 : A)).sub (hW.mul_const K)
  obtain ⟨b, hb⟩ := hInv
  have hInverse := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hInverse
  have hRewrite : (↑b⁻¹ : A) = B := by
    change (↑b⁻¹ : A) = Ring.inverse (1 - (U - v • M) * K)
    rw [← hb, Ring.inverse_unit]
  have hDeriv := (hInverse.comp_hasDerivAt v hInside).mul hW
  convert hDeriv using 1
  change -(B * M * (1 + K * (B * W))) = _
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hRewrite]
  change -(B * M * (1 + K * (B * W))) = -(B * (M * K) * B) * W + B * -M
  noncomm_ring

end Algebra

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem screened_mean_screening_derivative {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U M : UnitTorusOperator) (v : ℝ) (f : UnitTorusDomain)
    (hInv : IsUnit (1 - (U - v • M) * cutoffGreen m τ hm hτ))
    (hSym : ∀ x y, ⟪(U - v • M) x, y⟫_ℂ = ⟪x, (U - v • M) y⟫_ℂ) :
    let K := cutoffGreen m τ hm hτ
    let u := screenedInverse m τ hm hτ (U - v • M) (regularizedFree m τ hm hτ f)
    HasDerivAt (fun t ↦ τ * (⟪(f : UnitTorusL2), effectivePotential K (U - t • M) f⟫_ℂ).re)
      (-(τ * (⟪u, M u⟫_ℂ).re)) v := by
  intro K u
  let W := U - v • M
  let R := screenedInverse m τ hm hτ W
  let B := Ring.inverse (1 - W * K)
  let V := effectivePotential K W
  have hInv' : IsUnit (1 - W * K) := hInv
  have hR := screenedInverse_isDomainInverse hm hτ hInv
  have hRs := domainInverse_inner_symmetric hR (screenedOperator_inner_symmetric hm hτ W hSym)
  have hB : B = 1 + W * R := by
    have h := Ring.mul_inverse_cancel _ hInv'
    change (1 - W * K) * B = 1 at h
    rw [sub_mul, one_mul, mul_assoc] at h
    exact eq_add_of_sub_eq h
  have hKV : K * V = R * W := (mul_assoc K B W).symm
  have hu : (1 + K * V : UnitTorusOperator) (f : UnitTorusL2) = u := by
    rw [hKV]
    have h := hR.inverse_apply f
    change R (regularizedFree m τ hm hτ f - W (f : UnitTorusL2)) = (f : UnitTorusL2) at h
    change (f : UnitTorusL2) + R (W (f : UnitTorusL2)) = R (regularizedFree m τ hm hτ f)
    rw [map_sub] at h
    exact (eq_add_of_sub_eq h).symm
  have hAdj (x y : UnitTorusL2) : ⟪x, B y⟫_ℂ = ⟪(1 + K * V : UnitTorusOperator) x, y⟫_ℂ := by
    rw [hB, hKV]
    change ⟪x, y + W (R y)⟫_ℂ = ⟪x + R (W x), y⟫_ℂ
    rw [inner_add_right, inner_add_left, hRs, hSym]
  let innerMap : UnitTorusOperator →L[ℂ] ℂ := (innerSL ℂ (f : UnitTorusL2)).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 f)
  let L : UnitTorusOperator →L[ℝ] ℝ := Complex.reCLM.comp (innerMap.restrictScalars ℝ)
  have h := (L.hasFDerivAt.comp_hasDerivAt v (effective_potential_screening_derivative K U M v hInv')).const_mul τ
  apply h.congr_deriv
  change τ * (⟪(f : UnitTorusL2), -(B (M ((1 + K * V : UnitTorusOperator) f)))⟫_ℂ).re = _
  rw [inner_neg_right, Complex.neg_re, hAdj, hu, mul_neg]

set_option maxHeartbeats 650000 in
theorem expected_screened_mean_screening_derivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m τ c b d v ε : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hc : 0 < c) (hb : 0 ≤ b) (hε : 0 < ε)
    (U M : Ω → UnitTorusOperator) (f : UnitTorusDomain)
    (hMeas : ∀ (t : ℝ) (u : UnitTorusL2), Measurable (fun sample ↦ (U sample - t • M sample) u))
    (hM : ∀ u, Measurable (fun sample ↦ M sample u))
    (hMb : ∀ sample, ‖M sample‖ ≤ d)
    (hUb : ∀ t ∈ Metric.ball v ε, ∀ sample, ‖U sample - t • M sample‖ ≤ b)
    (hSym : ∀ t ∈ Metric.ball v ε, ∀ sample x y,
      ⟪(U sample - t • M sample) x, y⟫_ℂ = ⟪x, (U sample - t • M sample) y⟫_ℂ)
    (hGap : ∀ t ∈ Metric.ball v ε, ∀ sample (u : UnitTorusDomain),
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m τ hm hτ (U sample - t • M sample) u⟫_ℂ).re) :
    let K := cutoffGreen m τ hm hτ
    let u (sample : Ω) := screenedInverse m τ hm hτ (U sample - v • M sample)
      (regularizedFree m τ hm hτ f)
    HasDerivAt (fun t ↦ τ * ∫ sample,
      (⟪(f : UnitTorusL2), effectivePotential K (U sample - t • M sample) f⟫_ℂ).re ∂μ)
      (-(τ * ∫ sample, (⟪u sample, M sample (u sample)⟫_ℂ).re ∂μ)) v := by
  classical
  intro K u
  let W (t : ℝ) (sample : Ω) := U sample - t • M sample
  let w (t : ℝ) (sample : Ω) := screenedInverse m τ hm hτ (W t sample) (regularizedFree m τ hm hτ f)
  let F (t : ℝ) (sample : Ω) : ℝ :=
    if t ∈ Metric.ball v ε then τ * (⟪(f : UnitTorusL2), effectivePotential K (W t sample) f⟫_ℂ).re else 0
  let J (t : ℝ) (sample : Ω) := -(τ * (⟪w t sample, M sample (w t sample)⟫_ℂ).re)
  have hv : v ∈ Metric.ball v ε := Metric.mem_ball_self hε
  have hUnit (t : ℝ) (ht : t ∈ Metric.ball v ε) (sample : Ω) : IsUnit (1 - W t sample * K) :=
    screenedFactor_isUnit_of_positive_gap hm hτ hc (W t sample) (hSym t ht sample) (hGap t ht sample)
  have hFm (t : ℝ) : Measurable (F t) := by
    by_cases ht : t ∈ Metric.ball v ε
    · have hVec := measurable_effectivePotential_apply (W t) hb (hUb t ht) (hMeas t)
        hm hτ (hUnit t ht) (f : UnitTorusL2)
      have h := Complex.continuous_re.measurable.comp ((innerSL ℂ (f : UnitTorusL2)).measurable.comp hVec)
      simpa only [F, ht, if_pos] using measurable_const.mul h
    · simpa only [F, if_neg ht] using
        (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω ↦ (0 : ℝ)))
  have hWm : Measurable (w v) := by
    have hR := measurable_screenedInverse_of_apply (W v) hb (hUb v hv) (hMeas v) m τ hm hτ
    exact hR.apply_continuousLinearMap (regularizedFree m τ hm hτ f)
  have hJm : Measurable (J v) := by
    letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
    have hVec := measurable_operator_apply_random M hM hWm
    have hPair : Measurable (fun sample ↦ (w v sample, M sample (w v sample))) := hWm.prodMk hVec
    have hInner : Continuous (fun z : UnitTorusL2 × UnitTorusL2 ↦ ⟪z.1, z.2⟫_ℂ) :=
      continuous_fst.inner continuous_snd
    exact (measurable_const.mul (Complex.continuous_re.measurable.comp
      (hInner.measurable.comp hPair))).neg
  have hJb (t : ℝ) (ht : t ∈ Metric.ball v ε) (sample : Ω) :
      ‖J t sample‖ ≤ τ * (c⁻¹ * ‖regularizedFree m τ hm hτ f‖) ^ 2 * d := by
    have hR := (screenedInverse_of_positive_gap hm hτ hc (W t sample) (hSym t ht sample)
      (hGap t ht sample)).2
    have hw : ‖w t sample‖ ≤ c⁻¹ * ‖regularizedFree m τ hm hτ f‖ :=
      ((screenedInverse m τ hm hτ (W t sample)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    have hA := (Complex.abs_re_le_norm (⟪w t sample, M sample (w t sample)⟫_ℂ)).trans
      ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_left ((M sample).le_opNorm _) (norm_nonneg _)))
    have hProd : ‖w t sample‖ * (‖M sample‖ * ‖w t sample‖) ≤
        (c⁻¹ * ‖regularizedFree m τ hm hτ f‖) ^ 2 * d := by
      rw [mul_left_comm ‖w t sample‖, ← pow_two, mul_comm ‖M sample‖]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 2) (hMb sample) (norm_nonneg _) (sq_nonneg _)
    dsimp only [J]
    rw [norm_neg, norm_mul, Real.norm_of_nonneg hτ.le, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.trans hProd) hτ.le
  have hF0 : Integrable (F v) μ := by
    refine (integrable_const (τ * ‖(f : UnitTorusL2)‖ ^ 2 * (b + b ^ 2 * c⁻¹))).mono'
      (hFm v).aestronglyMeasurable (Eventually.of_forall fun sample ↦ ?_)
    have hV := (effective_fields_norm_le hm hτ hc (W v sample) (hSym v hv sample)
      (hGap v hv sample)).1
    have hVB : ‖effectivePotential K (W v sample)‖ ≤ b + b ^ 2 * c⁻¹ := hV.trans
      (add_le_add (hUb v hv sample) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hUb v hv sample) 2) (inv_nonneg.mpr hc.le)))
    simp only [F, if_pos hv]
    rw [norm_mul, Real.norm_of_nonneg hτ.le, Real.norm_eq_abs]
    have hI := (Complex.abs_re_le_norm (⟪(f : UnitTorusL2), effectivePotential K (W v sample) f⟫_ℂ)).trans
      ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left
        ((effectivePotential K (W v sample)).le_opNorm _) (norm_nonneg _)))
    calc
      _ ≤ τ * (‖(f : UnitTorusL2)‖ * (‖effectivePotential K (W v sample)‖ * ‖(f : UnitTorusL2)‖)) :=
        mul_le_mul_of_nonneg_left hI hτ.le
      _ = τ * ‖(f : UnitTorusL2)‖ ^ 2 * ‖effectivePotential K (W v sample)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hVB (mul_nonneg hτ.le (sq_nonneg _))
  have hDeriv (sample : Ω) (t : ℝ) (ht : t ∈ Metric.ball v ε) : HasDerivAt (fun s ↦ F s sample) (J t sample) t := by
    have h := screened_mean_screening_derivative hm hτ (U sample) (M sample) t f
      (hUnit t ht sample) (hSym t ht sample)
    apply h.congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
    exact if_pos hs
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (Eventually.of_forall (fun t ↦ (hFm t).aestronglyMeasurable)) hF0 hJm.aestronglyMeasurable
    (Eventually.of_forall (fun sample t ht ↦ hJb t ht sample)) (integrable_const _)
    (Eventually.of_forall hDeriv)).2
  have hJ : (∫ sample, J v sample ∂μ) = -(τ * ∫ sample, (⟪u sample, M sample (u sample)⟫_ℂ).re ∂μ) := by
    simp only [J, w, W, u, integral_neg, integral_const_mul]
  rw [hJ] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hv] with t ht
  simp only [F, W, if_pos ht, integral_const_mul]

end FixedMass
