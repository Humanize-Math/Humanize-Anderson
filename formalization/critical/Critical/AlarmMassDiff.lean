import FixedMass.ScaleDifferentiation

/-! Uniform Fourier multiplier differentiation for arbitrary positive
frequencies. Evaluate the massive estimate of ScaleDifferentiation at
the constant mode with the desired frequency as its mass. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D Set FixedMass
open scoped FixedMass Topology InnerProductSpace ENNReal

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

private theorem mode_bound (T : UnitTorusOperator) (b : ℂ)
    (h : ∀ u : UnitTorusL2, (torusOperatorFourierBasis 1).repr (T u) 0 =
      b * (torusOperatorFourierBasis 1).repr u 0) : ‖b‖ ≤ ‖T‖ := by
  let e := torusOperatorFourierBasis 1
  have he : ‖e 0‖ = 1 := e.orthonormal.norm_eq_one 0
  have hu : e.repr (e 0) 0 = 1 := by
    rw [HilbertBasis.repr_apply_apply,inner_self_eq_norm_sq_to_K,he]
    simp
  have hv := h (e 0)
  rw [show (torusOperatorFourierBasis 1).repr (e 0) 0 = 1 from hu,mul_one] at hv
  rw [← hv]
  calc
    _ ≤ ‖e.repr (T (e 0))‖ := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) _ _
    _ = ‖T (e 0)‖ := e.repr.norm_map _
    _ ≤ ‖T‖*‖e 0‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [he,mul_one]

private theorem multiplier_bound (T : UnitTorusOperator) (b : Grid 4 → ℂ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ k, ‖b k‖ ≤ C)
    (h : ∀ u : UnitTorusL2, ∀ k, (torusOperatorFourierBasis 1).repr (T u) k =
      b k * (torusOperatorFourierBasis 1).repr u k) : ‖T‖ ≤ C := by
  have he : T = torusFourierMultiplier b hc hb := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [h,torusFourierMultiplier_repr]
  rw [he]
  exact torusFourierMultiplier_norm_le _ _ _

private theorem zero_mode (m : ℝ) : massiveFrequency m 0 = m := by
  simp [massiveFrequency,squareSum,periodicFrequency]

variable {K H : ℝ → UnitTorusOperator} {a : Grid 4 → ℝ} (ha : ∀ k, 0 < a k)
    (hK : ∀ {s : ℝ}, 0 < s → ∀ u k, (torusOperatorFourierBasis 1).repr (K s u) k =
      (cutoffGreenSymbol s (a k) : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (hH : ∀ {s : ℝ}, 0 < s → ∀ u k, (torusOperatorFourierBasis 1).repr (H s u) k =
      (freeHeatSymbol s (a k) : ℂ) * (torusOperatorFourierBasis 1).repr u k)

include ha hH

theorem heat_sub {s t b : ℝ} (hb : 0 < b) (hs : b ≤ s) (ht : b ≤ t) :
    ‖H s-H t‖ ≤ b⁻¹ * ‖s-t‖ := by
  let w (k : Grid 4) := (freeHeatSymbol s (a k) : ℂ) - (freeHeatSymbol t (a k) : ℂ)
  have ps := hb.trans_le hs
  have pt := hb.trans_le ht
  apply multiplier_bound _ w (by positivity)
  · intro k
    refine le_trans (mode_bound _ _ ?_)
      (norm_massiveHeatPath_sub_le (ha k) hb hs ht)
    intro u
    rw [massiveHeatPath_of_pos ps,massiveHeatPath_of_pos pt,ContinuousLinearMap.sub_apply,
      map_sub,lp.coeFn_sub,Pi.sub_apply,massiveHeat_repr,massiveHeat_repr,zero_mode]
    exact (sub_mul _ _ _).symm
  · intro u k
    rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,hH ps,hH pt]
    exact (sub_mul _ _ _).symm

theorem heat_cont {s : ℝ} (hs : 0 < s) : ContinuousAt H s := by
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨min (s/2) (s/2*ε),by positivity,?_⟩
  intro t ht
  rw [dist_eq_norm,Real.norm_eq_abs] at ht
  have hu := lt_min_iff.mp ht
  have hw : s/2 ≤ t := by linarith only [(abs_lt.mp hu.1).1]
  rw [dist_eq_norm]
  exact (heat_sub ha hH (half_pos hs) hw (half_lt_self hs).le).trans_lt
    ((inv_mul_lt_iff₀ (half_pos hs)).mpr hu.2)

include hK in
theorem green_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt K (H s) s := by
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff,
    tendsto_zero_iff_norm_tendsto_zero]
  have hw : Tendsto (fun t : ℝ => (s/2)⁻¹ * ‖t-s‖) (𝓝[≠] s) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (s/2)⁻¹ * ‖t-s‖) := by fun_prop
    simpa only [sub_self,norm_zero,mul_zero] using
      (hc.tendsto s).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hw
  have hh : ∀ᶠ t : ℝ in 𝓝[≠] s, s/2 ≤ t :=
    (show ∀ᶠ t : ℝ in 𝓝 s, s/2 ≤ t from Ici_mem_nhds (half_lt_self hs)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hh,self_mem_nhdsWithin] with t ht ht'
  have pt := (half_pos hs).trans_le ht
  let w (k : Grid 4) := (slope (fun u => cutoffGreenSymbol u (a k)) s t -
    freeHeatSymbol s (a k) : ℝ)
  apply multiplier_bound _ (fun k => (w k:ℂ)) (by positivity)
  · intro k
    refine le_trans (mode_bound _ _ ?_) (cutoffGreenPath_slope_bound (ha k) hs ht ht')
    intro u
    simp only [slope_def_module, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ← Complex.coe_smul, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul,cutoffGreenPath_of_pos (ha k) pt,cutoffGreenPath_of_pos (ha k) hs,
      cutoffGreen_repr,massiveHeat_repr,w,Complex.ofReal_sub,Complex.ofReal_mul,zero_mode]
    ring
  · intro u k
    simp only [slope_def_module, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ← Complex.coe_smul, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul,hK pt,hK hs,hH hs,w,Complex.ofReal_sub,Complex.ofReal_mul]
    ring

end Critical.Shield.Alarm.Mass
