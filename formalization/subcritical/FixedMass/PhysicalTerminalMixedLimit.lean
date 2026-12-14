import FixedMass.PhysicalTerminalWhiteNoiseResponse

/-! Quantitative rate of the physical terminal mixed constant-mode coefficient. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMixedLimit_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem abs_normalized_physicalMixedVZCovariance_sub_marked_le_rate
    [IsProbabilityMeasure P] {n : ℕ} {m r B strength ε δ t : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hrm : r ^ 2 * m ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε) (ht : 0 < t)
    (hg : coupling strength ε ≠ 0) (hδ : 0 < δ) (counterterm L Aclip : ℝ) (q : Fin n → ScreeningRadius)
    (e : Fin 2 × Bool ≃ Fin 4) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (I : Fin n → ℝ) (hδStages : ∀ i, (q i).delta = δ)
    (hClip : P.real {ω | clampedPotential B strength ε (φ.sample W ε ω) ≠ rawPotential strength ε (φ.sample W ε ω)} ≤
      Real.exp (-Aclip * L))
    (hRare : let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      ∀ i x, physicalScreeningProductLaw P L (screeningPrefixRadii q i)
        {ω | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (screeningPrefixRadii q i))
            ω x < 5 * (q i).delta} ≤ ENNReal.ofReal (Real.exp (-(I i) * L)))
    (hGap : ∀ (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm hr δ ((A b).operator t)) :
    let ξ := φ.sample W ε
    let U := clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)
    let A := physicalScreeningOnProduct m hm U q
    let ν := physicalScreeningProductLaw P L q
    let τ := r ^ 2
    let hτ := pow_pos hr 2
    let g := coupling strength ε
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    |((∫ x, physicalRelativeCumulant ν ht V e x) / ((g : ℂ) ^ 2)).re -
      ∫ p, physicalTerminalConstantMarked m τ hm hτ A p ∂ν| ≤
      8 * (δ⁻¹) ^ 2 * Real.exp (-Aclip * L) +
        (4 * (2 * δ⁻¹ + 1) * actualActivationDerivConstant δ) *
          (r⁻¹ ^ 2 * L ^ 2 * ∑ i : Fin n, (q i).radius⁻¹ ^ 2 * Real.exp (-(I i) * L)) := by
  intro ξ U A ν τ hτ g V
  let K : ℝ≥0 := ⟨|g|, abs_nonneg _⟩
  let C := actualActivationDerivConstant δ
  let S := ∑ i : Fin n, (q i).radius⁻¹ ^ 2 * Real.exp (-(I i) * L)
  have h := abs_normalized_physicalMixedVZCovariance_sub_marked_le hm hr hrm hB hε ht hg hδ counterterm L q
    e φ W (fun i ↦ (hδStages i).symm ▸ hδ) hGap
  have hScore := toReal_lintegral_physicalScreeningRareCountOnProduct_le_rate P m hm K U q L δ I hδStages hRare
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left hClip (by positivity)) ?_)
  have hC : 0 ≤ 2 * (2 * (2 * δ⁻¹ + 1) / τ) := by positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScore hC) (abs_nonneg g)).trans_eq ?_
  change 2 * (2 * (2 * δ⁻¹ + 1) / r ^ 2) * (C * |g| * L ^ 2 * S) / |g| =
    (4 * (2 * δ⁻¹ + 1) * C) * (r⁻¹ ^ 2 * L ^ 2 * S)
  field_simp [hr.ne', abs_ne_zero.mpr hg]
  ring

set_option maxHeartbeats 1300000 in
/-- The literal normalized mixed covariance converges once the marked
response limit and the pre-stage rare estimates of the physical path hold. -/
theorem tendsto_physical_terminal_mixed_constant_covariance
    [IsProbabilityMeasure P] {m B strength δ Aclip c₀ γ N₀ : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (hδ : 0 < δ) (hClipPos : 0 < Aclip) (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (I : ∀ ε, Fin (n ε) → ℝ)
    (r counterterm : ℝ → ℝ) (hr : ∀ ε, 0 < r ε) (e : Fin 2 × Bool ≃ Fin 4)
    (hFinal : ∀ᶠ ε in cutoffFilter, r ε = finalRadius (logCutoff ε) ∧ r ε ^ 2 * m ≤ 1)
    (hCount : ∀ᶠ ε in cutoffFilter, (n ε : ℝ) ≤ N₀ * logCutoff ε)
    (hBudget : ∀ᶠ ε in cutoffFilter, ∀ i, 2 * (1 - scaleFraction ε c₀ (q ε i).radius) + γ ≤ I ε i)
    (hδStages : ∀ᶠ ε in cutoffFilter, ∀ i, (q ε i).delta = δ)
    (hClip : ∀ᶠ ε in cutoffFilter, P.real {ω | clampedPotential B strength ε (φ.sample W ε ω) ≠
        rawPotential strength ε (φ.sample W ε ω)} ≤ Real.exp (-Aclip * logCutoff ε))
    (hRare : ∀ᶠ ε in cutoffFilter,
      let U := clampedScreeningInitial hB strength ε (counterterm ε)
        (φ.sample W ε) (φ.measurable_sample W ε)
      ∀ i x, physicalScreeningProductLaw P (logCutoff ε) (screeningPrefixRadii (q ε) i)
        {ω | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm U (screeningPrefixRadii (q ε) i))
            ω x < 5 * (q ε i).delta} ≤ ENNReal.ofReal (Real.exp (-(I ε i) * logCutoff ε)))
    (hGap : ∀ᶠ ε in cutoffFilter, ∀ (k : Fin (n ε) → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts (q ε) k c
      let U := constantGaussianScreeningInitial hB strength ε (counterterm ε) noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm (hr ε) δ ((A b).operator t))
    (hResponse : Tendsto (fun ε ↦
      let U := clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let A := physicalScreeningOnProduct m hm U (q ε)
      ∫ p, physicalTerminalConstantMarked m (r ε ^ 2) hm (pow_pos (hr ε) 2) A p
        ∂physicalScreeningProductLaw P (logCutoff ε) (q ε)) cutoffFilter (𝓝 (responseFlow strength 1))) :
    Tendsto (fun ε ↦
      let ν := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let V := physicalMixedVZOperators φ W m (r ε ^ 2) hm (pow_pos (hr ε) 2) hB strength ε (counterterm ε) (q ε)
      ((∫ x, physicalRelativeCumulant ν (pow_pos (hr ε) 2) V e x) / ((coupling strength ε : ℂ) ^ 2)).re)
      cutoffFilter (𝓝 ((beta strength)⁻¹)) := by
  let s (ε : ℝ) := Finset.range (n ε)
  let b (ε : ℝ) (j : ℕ) := if hj : j < n ε then (q ε ⟨j,hj⟩).radius else 1
  let J (ε : ℝ) (j : ℕ) := if hj : j < n ε then I ε ⟨j,hj⟩ else 0
  have hC : ∀ᶠ ε in cutoffFilter, (s ε).card ≤ N₀ * logCutoff ε :=
    hCount.mono fun ε hε ↦ by simpa [s] using hε
  have hBdg : ∀ᶠ ε in cutoffFilter, ∀ j ∈ s ε, 0 < b ε j ∧
      2 * (1 - scaleFraction ε c₀ (b ε j)) + γ ≤ J ε j := by
    filter_upwards [hBudget] with ε hε
    intro j hj
    have h := Finset.mem_range.mp hj
    simpa [b, J, h] using And.intro (q ε ⟨j,h⟩).radius_pos (hε ⟨j,h⟩)
  have hRate := tendsto_terminalResponse_probabilityDerivative_scale_sum s b J hc₀ hγ hC hBdg
  let A (ε : ℝ) := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
  let ν (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
  let Z (ε : ℝ) := physicalMixedVZOperators φ W m (r ε ^ 2) hm (pow_pos (hr ε) 2) hB strength ε (counterterm ε) (q ε)
  let F (ε : ℝ) := ((∫ x, physicalRelativeCumulant (ν ε) (pow_pos (hr ε) 2) (Z ε) e x) /
    ((coupling strength ε : ℂ) ^ 2)).re
  let N (ε : ℝ) := ∫ p, physicalTerminalConstantMarked m (r ε ^ 2) hm (pow_pos (hr ε) 2) (A ε) p ∂ν ε
  let D (ε : ℝ) := 8 * (δ⁻¹) ^ 2 * Real.exp (-Aclip * logCutoff ε) +
    (4 * (2 * δ⁻¹ + 1) * actualActivationDerivConstant δ) * ((finalRadius (logCutoff ε))⁻¹ ^ 2 *
      (logCutoff ε) ^ 2 * ∑ i ∈ s ε, (b ε i)⁻¹ ^ 2 * Real.exp (-(J ε i) * logCutoff ε))
  have hL : Tendsto logCutoff cutoffFilter atTop := by
    have h : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact h.congr fun ε ↦ by simp only [logCutoff, one_div, Real.log_inv]
  have hClipDecay : Tendsto (fun ε ↦ Real.exp (-Aclip * logCutoff ε)) cutoffFilter (𝓝 0) := by
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 Aclip hClipPos).comp hL
  have hD : Tendsto D cutoffFilter (𝓝 0) := by
    simpa only [D, mul_zero, add_zero] using
      (hClipDecay.const_mul (8 * (δ⁻¹) ^ 2)).add
        (hRate.const_mul (4 * (2 * δ⁻¹ + 1) * actualActivationDerivConstant δ))
  have hDiff : ∀ᶠ ε in cutoffFilter, ‖F ε - N ε‖ ≤ D ε := by
    filter_upwards [self_mem_nhdsWithin, coupling_eventually_pos_real_cutoff hstrength, hFinal,
      hRare, hClip, hGap, hδStages] with ε hε hg hFinal' hRare' hClip' hGap' hδ'
    have h := abs_normalized_physicalMixedVZCovariance_sub_marked_le_rate hm (hr ε) hFinal'.2 hB hε (pow_pos (hr ε) 2)
      hg.ne' hδ (counterterm ε) (logCutoff ε) Aclip (q ε) e φ W (I ε) hδ' hClip' hRare' hGap'
    have hSum : (∑ i : Fin (n ε), (q ε i).radius⁻¹ ^ 2 * Real.exp (-(I ε i) * logCutoff ε)) =
        ∑ i ∈ s ε, (b ε i)⁻¹ ^ 2 * Real.exp (-(J ε i) * logCutoff ε) := by
      unfold s
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [b, J, i.isLt]
    change ‖F ε - N ε‖ ≤ D ε
    change |F ε - N ε| ≤ _ at h
    simpa only [Real.norm_eq_abs, D, hFinal'.1, hSum] using h
  have hZero : Tendsto (fun ε ↦ F ε - N ε) cutoffFilter (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hDiff hD)
  have hN : Tendsto N cutoffFilter (𝓝 ((beta strength)⁻¹)) := by
    simpa only [responseFlow_terminal hstrength hcrit] using hResponse
  change Tendsto F cutoffFilter (𝓝 (beta strength)⁻¹)
  have h := hZero.add hN
  simpa only [sub_add_cancel, zero_add] using h

end
end FixedMass
