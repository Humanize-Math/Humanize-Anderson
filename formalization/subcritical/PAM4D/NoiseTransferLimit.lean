import PAM4D.NoiseEuclideanVersion
import PAM4D.NoiseTransfer
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Convergence in probability for the normalized weighted Dyson comparison. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

theorem physicalMollifierPair_exists {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {R B ε : ℝ} (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B) :
    ∃ (ξE : Coordinates 4 → Ω → ℝ) (ξT : PAMTorus (bridgeGrowingPeriod ε) → Ω → ℝ),
      Measurable (Function.uncurry ξE) ∧ Measurable (Function.uncurry ξT) ∧
      (∀ ω, Continuous (fun x => ξE x ω)) ∧ (∀ ω, Continuous (fun z => ξT z ω)) ∧
      ∀ (hε : 0 < ε) (hL : 1 ≤ bridgeGrowingPeriod ε),
        let L := bridgeGrowingPeriod ε
        letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
        let hm := realMollifierDilation4_measurable ε hφ.continuous.measurable
        let hs := realMollifierDilation4_support hε hSupport
        let hb := realMollifierDilation4_abs_bound hε hB
        let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
        (∀ x, ξE x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hm hs hb x)) ∧
          ∀ z, ξT z =ᵐ[P] (centeredPeriodicWhiteNoise W L).evaluate
            (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
              (torusRealMollifier_abs_le hL hr hs hb) z) := by
  by_cases h : 0 < ε ∧ 1 ≤ bridgeGrowingPeriod ε
  · obtain ⟨hε, hL⟩ := h
    let L := bridgeGrowingPeriod ε
    letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
    have hDil : ContDiff ℝ 1 (realMollifierDilation4 ε φ) :=
      contDiff_const.mul (hφ.comp (contDiff_const.smul contDiff_id))
    have hSupp : HasCompactSupport (realMollifierDilation4 ε φ) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coordinates 4) (ε * R))
      intro z hz
      by_contra hn
      have hfar : ε * R < ‖z‖ :=
        lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn)
      exact hz (realMollifierDilation4_support hε hSupport z hfar)
    obtain ⟨ξE, hEm, hEa, hEc⟩ := exists_continuous_euclideanWhiteNoise W
      (mul_nonneg hε.le hR) hDil hSupp (realMollifierDilation4_support hε hSupport)
      (realMollifierDilation4_abs_bound hε hB)
    obtain ⟨ξT, hTm, hTa, hTc⟩ := exists_continuous_periodizedWhiteNoise hL
      (mul_nonneg hε.le hR) (centeredPeriodicWhiteNoise W L) hDil hSupp
      (realMollifierDilation4_support hε hSupport) (realMollifierDilation4_abs_bound hε hB)
    exact ⟨ξE, ξT, hEm, hTm, hEc, hTc, fun _ _ => ⟨hEa, hTa⟩⟩
  · exact ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const,
      fun _ => continuous_const, fun _ => continuous_const, fun hε hL => (h ⟨hε, hL⟩).elim⟩

/-- There are jointly measurable continuous versions of the coupled
mollified fields for which the normalized weighted (H^{-7}) norm of
the whole-space and growing torus kernel difference vanishes in probability. -/
theorem exists_coupledMollifiedBridgeTransfer_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {R B K Λ D α p τ T : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ)
    (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0) {coupling : ℝ} (hcoup : |coupling| ≤ Λ)
    (shift : ℝ → ℝ) (hShift : ∀ᶠ ε : ℝ in 𝓝[>] 0, |shift ε| ≤ D * bridgeGrowingPeriod ε) :
    ∃ (ξE : ℝ → Coordinates 4 → Ω → ℝ) (ξT : (ε : ℝ) → PAMTorus (bridgeGrowingPeriod ε) → Ω → ℝ),
      (∀ ε, Measurable (Function.uncurry (ξE ε))) ∧ (∀ ε, Measurable (Function.uncurry (ξT ε))) ∧
      (∀ ε ω, Continuous (fun x => ξE ε x ω)) ∧ (∀ ε ω, Continuous (fun z => ξT ε z ω)) ∧
      (∀ ε (hε : 0 < ε) (hL : 1 ≤ bridgeGrowingPeriod ε),
        let L := bridgeGrowingPeriod ε
        letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
        let hm := realMollifierDilation4_measurable ε hφ.continuous.measurable
        let hs := realMollifierDilation4_support hε hSupport
        let hb := realMollifierDilation4_abs_bound hε hB
        let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
        (∀ x, ξE ε x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hm hs hb x)) ∧
          ∀ z, ξT ε z =ᵐ[P] (centeredPeriodicWhiteNoise W L).evaluate
            (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
              (torusRealMollifier_abs_le hL hr hs hb) z)) ∧
      TendstoInMeasure P (fun ε ω =>
        let g := coupling / Real.sqrt (-Real.log ε)
        (Real.sqrt |Real.log ε| / |coupling|) *
          bridgeTransferH7Norm (bridgeTransferWeightedCutoff α p χ
            (bridgeNoisePotential g (shift ε) (ξT ε) ω) (bridgeNoisePotential g (shift ε) (ξE ε) ω)))
        (𝓝[>] 0) (fun _ => 0) := by
  choose ξE ξT hEm hTm hEc hTc hVersion using fun ε : ℝ =>
    physicalMollifierPair_exists W (ε := ε) hR hφ hSupport hB
  refine ⟨ξE, ξT, hEm, hTm, hEc, hTc, hVersion, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  obtain ⟨C, hC, hProb⟩ := coupledMollifiedBridgeTransfer_probability W hR hB₀ hK₀ hΛ hD
    hφ.continuous.measurable hSupport hB hK hα hp hτ hT χ hχ hχI hχSupport hcoup hδ
  have hZero : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => ENNReal.ofReal (C * ε ^ 2)) :=
      ENNReal.continuous_ofReal.comp ((continuous_const : Continuous (fun _ : ℝ => C)).mul (continuous_id.pow 2))
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
    (.of_forall fun _ => zero_le _) ?_
  filter_upwards [hProb, hShift, self_mem_nhdsWithin, bridgeGrowingPeriod_tendsto.eventually_ge_atTop (1 : ℝ)]
    with ε hεProb hεShift hε hL
  obtain ⟨hEa, hTa⟩ := hVersion ε hε hL
  have h := hεProb hε hL (ξE ε) (ξT ε) hEa hTa (hEc ε) (hTc ε) (shift ε) hεShift
  have hnon (ω : Ω) : 0 ≤ (Real.sqrt |Real.log ε| / |coupling|) *
      bridgeTransferH7Norm (bridgeTransferWeightedCutoff α p χ
        (bridgeNoisePotential (coupling / Real.sqrt (-Real.log ε)) (shift ε) (ξT ε) ω)
        (bridgeNoisePotential (coupling / Real.sqrt (-Real.log ε)) (shift ε) (ξE ε) ω)) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
  simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hnon _)] using h

end PAM4D
