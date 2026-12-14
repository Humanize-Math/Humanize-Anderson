import PAM4D.NoiseTransferLimit
import PAM4D.BridgeRandomH7
import PAM4D.Main

/-! Whole-space Slutsky transfer in the actual weighted Fourier Hilbert space. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : SecondCountableTopology WholeGaussianH7Part := by
  infer_instance

instance : BorelSpace BridgeH7 := Pi.borelSpace

structure BridgePhysicalNoiseFamily {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {R B : ℝ} (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B) where
  whole : ℝ → Coordinates 4 → Ω → ℝ
  torus : (ε : ℝ) → PAMTorus (bridgeGrowingPeriod ε) → Ω → ℝ
  wholeMeasurable : ∀ ε, Measurable (Function.uncurry (whole ε))
  torusMeasurable : ∀ ε, Measurable (Function.uncurry (torus ε))
  wholeContinuous : ∀ ε ω, Continuous (fun x => whole ε x ω)
  torusContinuous : ∀ ε ω, Continuous (fun z => torus ε z ω)
  version : ∀ ε (hε : 0 < ε) (hL : 1 ≤ bridgeGrowingPeriod ε),
    let L := bridgeGrowingPeriod ε
    letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε⟩
    let hm := realMollifierDilation4_measurable ε hφ.continuous.measurable
    let hs := realMollifierDilation4_support hε hSupport
    let hb := realMollifierDilation4_abs_bound hε hB
    let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
    (∀ x, whole ε x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hm hs hb x)) ∧
      ∀ z, torus ε z =ᵐ[P] (centeredPeriodicWhiteNoise W L).evaluate
        (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
          (torusRealMollifier_abs_le hL hr hs hb) z)

/-- A fixed choice of continuous realizations of the mollified fields. -/
def bridgePhysicalNoiseFamily {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P)
    {R B : ℝ} (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B) :
    BridgePhysicalNoiseFamily W hR hφ hSupport hB := by
  classical
  let e (ε : ℝ) := Classical.choose (physicalMollifierPair_exists W (ε := ε) hR hφ hSupport hB)
  let t (ε : ℝ) := Classical.choose (Classical.choose_spec
    (physicalMollifierPair_exists W (ε := ε) hR hφ hSupport hB))
  have h (ε : ℝ) := Classical.choose_spec (Classical.choose_spec
    (physicalMollifierPair_exists W (ε := ε) hR hφ hSupport hB))
  exact ⟨e, t, fun ε => (h ε).1, fun ε => (h ε).2.1, fun ε => (h ε).2.2.1,
    fun ε => (h ε).2.2.2.1, fun ε => (h ε).2.2.2.2⟩

def bridgeNoiseCutoffCoupling (coupling ε : ℝ) : ℝ := coupling / Real.sqrt (-Real.log ε)

def bridgeWholeH7Model {Ω : Type*} (α p : ℝ) (χ : ℝ → ℝ) (coupling : ℝ) (shift : ℝ → ℝ)
    (ξ : ℝ → Space4 → Ω → ℝ) (ε : ℝ) (ω : Ω) : BridgeH7 :=
  bridgeH7Element (bridgeWholeCutoff α p χ (bridgeNoisePotential (bridgeNoiseCutoffCoupling coupling ε) (shift ε) (ξ ε) ω))

def bridgeTorusH7Model {Ω : Type*} (α p : ℝ) (χ : ℝ → ℝ) (coupling : ℝ) (shift : ℝ → ℝ)
    (ξ : (ε : ℝ) → PAMTorus (bridgeGrowingPeriod ε) → Ω → ℝ) (ε : ℝ) (ω : Ω) : BridgeH7 :=
  if 0 < ε then bridgeH7Element (bridgeTorusCutoff α p χ
    (bridgeNoisePotential (bridgeNoiseCutoffCoupling coupling ε) (shift ε) (ξ ε) ω)) else 0

private theorem bridgeNoisePotential_family_measurable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (g d : ℝ) {ξ : X → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ)) :
    Measurable (Function.uncurry (bridgeNoisePotential g d ξ)) :=
  Complex.continuous_ofReal.measurable.comp (((hξ.comp measurable_swap).const_mul g).add_const d)

theorem bridgeWholeH7Model_measurable {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (coupling : ℝ) (shift : ℝ → ℝ)
    {ξ : ℝ → Space4 → Ω → ℝ} (hξ : ∀ ε, Measurable (Function.uncurry (ξ ε))) (ε : ℝ) :
    Measurable (bridgeWholeH7Model α p χ coupling shift ξ ε) := by
  apply bridgeH7Element_measurable
  exact bridgeWholeCutoff_family_measurable α hp hχ (bridgeNoisePotential_family_measurable _ _ (hξ ε))

theorem bridgeTorusH7Model_measurable {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (coupling : ℝ) (shift : ℝ → ℝ)
    {ξ : (ε : ℝ) → PAMTorus (bridgeGrowingPeriod ε) → Ω → ℝ}
    (hξ : ∀ ε, Measurable (Function.uncurry (ξ ε))) (ε : ℝ) :
    Measurable (bridgeTorusH7Model α p χ coupling shift ξ ε) := by
  by_cases hε : 0 < ε
  · letI : Fact (0 < bridgeGrowingPeriod ε) := ⟨bridgeGrowingPeriod_pos hε⟩
    have hEq : bridgeTorusH7Model α p χ coupling shift ξ ε = fun ω =>
        bridgeH7Element (bridgeTorusCutoff α p χ
          (bridgeNoisePotential (bridgeNoiseCutoffCoupling coupling ε) (shift ε) (ξ ε) ω)) :=
      funext fun _ => if_pos hε
    rw [hEq]
    apply bridgeH7Element_measurable
    exact bridgeTorusCutoff_family_measurable α hp hχ (bridgeNoisePotential_family_measurable _ _ (hξ ε))
  · have hEq : bridgeTorusH7Model α p χ coupling shift ξ ε = fun _ => 0 :=
      funext fun _ => if_neg hε
    rw [hEq]
    exact measurable_const

private theorem bridgeH7_error_norm_le {L α p τ T a b : ℝ} [hL : Fact (0 < L)]
    (hL₁ : 1 ≤ L) (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ)
    (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0) {U : PAMTorus L → ℂ} {V : Space4 → ℂ}
    (hUm : Measurable U) (hVm : Measurable V) (hU : ∀ z, ‖U z‖ ≤ a) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖) :
    ‖bridgeH7Element (bridgeWholeCutoff α p χ V) - bridgeH7Element (bridgeTorusCutoff α p χ U)‖ ≤
      bridgeTransferH7Norm (bridgeTransferWeightedCutoff α p χ U V) := by
  have hmT := bridgeTorusCutoff_measurable α (by linarith : 0 ≤ p) hχ hUm
  have hmE := bridgeWholeCutoff_measurable α (by linarith : 0 ≤ p) hχ hVm
  have hiT := bridgeTorusCutoff_integrable hL₁ hα hp hτ ha hχ hχI hχSupport hUm hU
  have hiE := bridgeWholeCutoff_integrable hα hp hτ hT ha hb hχ hχI hχSupport hVm hV
  have h := bridgeH7Element_norm_le (bridgeTorusCutoff α p χ U - bridgeWholeCutoff α p χ V) (hmT.sub hmE)
  rw [bridgeH7Element_sub hmT hmE hiT hiE, bridgeCutoffs_sub hL.out ha hb hU hV] at h
  rwa [norm_sub_rev] at h

/-- For the physical common-noise pair, the normalized actual
weighted Fourier error tends to zero in measure. -/
theorem coupledMollifiedH7_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P}
    {R B K Λ D α p τ T : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (N : BridgePhysicalNoiseFamily W hR hφ hSupport hB)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ) (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    {coupling : ℝ} (hcoup : |coupling| ≤ Λ) (shift : ℝ → ℝ)
    (hShift : ∀ᶠ ε : ℝ in 𝓝[>] 0, |shift ε| ≤ D * bridgeGrowingPeriod ε) :
    TendstoInMeasure P (fun ε ω => (bridgeNoiseCutoffCoupling coupling ε)⁻¹ •
      (bridgeWholeH7Model α p χ coupling shift N.whole ε ω - bridgeTorusH7Model α p χ coupling shift N.torus ε ω))
      (𝓝[>] 0) 0 := by
  let a := 330 * Λ * physicalNoiseScale R B K
  have ha : 0 ≤ a := mul_nonneg (by positivity) (physicalNoiseScale_pos hR hB₀ hK₀).le
  rw [tendstoInMeasure_iff_norm]
  simp only [Pi.zero_apply, sub_zero]
  intro δ hδ
  let cmp (ε : ℝ) (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ) : ℝ :=
    ‖(bridgeNoiseCutoffCoupling coupling ε)⁻¹ •
      (bridgeH7Element (bridgeWholeCutoff α p χ V) - bridgeH7Element (bridgeTorusCutoff α p χ U))‖
  have hD₀ := bridgeTransferWeightedCutoff_H7_normalized_small (A := a + D) (b := a)
    (add_nonneg ha hD) ha hα hp hτ hT χ hχ hχI hχSupport coupling hδ
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hLarge := bridgeGrowingPeriod_tendsto.eventually_ge_atTop (1 : ℝ)
  have hDet : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ (a + D) * bridgeGrowingPeriod ε) →
        (∀ z, ‖V z‖ ≤ (a + D) * bridgeGrowingPeriod ε + a * ‖z‖) →
        (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z) →
        cmp ε U V < δ := by
    filter_upwards [hD₀, hSmall, hLarge, self_mem_nhdsWithin] with ε hdet hε₁ hL₁ hε
    have hε₀ : 0 < ε := hε
    letI : Fact (0 < bridgeGrowingPeriod ε) := ⟨bridgeGrowingPeriod_pos hε₀⟩
    intro U V hUm hVm hU hV hEq
    have hLog : Real.log ε ≤ 0 := Real.log_nonpos hε₀.le hε₁.le
    have hScale : ‖(bridgeNoiseCutoffCoupling coupling ε)⁻¹‖ = Real.sqrt |Real.log ε| / |coupling| := by
      rw [bridgeNoiseCutoffCoupling, inv_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonpos hLog]
    dsimp only [cmp]
    rw [norm_smul, hScale]
    exact (mul_le_mul_of_nonneg_left
      (bridgeH7_error_norm_le hL₁ hα hp hτ hT (mul_nonneg (add_nonneg ha hD) (bridgeGrowingPeriod_pos hε₀).le)
        ha hχ hχI hχSupport hUm hVm hU hV)
      (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).trans_lt (hdet U V hUm hVm hU hV hEq)
  obtain ⟨C, hC, hProb⟩ := coupledMollifiedBridgeTransfer_probability_of_envelopes W
    hR hB₀ hK₀ hΛ hφ.continuous.measurable hSupport hB hK hcoup cmp hDet
  have hZero : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => ENNReal.ofReal (C * ε ^ 2)) :=
      ENNReal.continuous_ofReal.comp ((continuous_const : Continuous (fun _ : ℝ => C)).mul (continuous_id.pow 2))
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
    (.of_forall fun _ => zero_le _) ?_
  filter_upwards [hProb, hShift, self_mem_nhdsWithin, hLarge] with ε hεProb hεShift hε hL
  have hε₀ : 0 < ε := hε
  obtain ⟨hEa, hTa⟩ := N.version ε hε₀ hL
  have h := hεProb hε₀ hL (N.whole ε) (N.torus ε) hEa hTa (N.wholeContinuous ε) (N.torusContinuous ε) (shift ε) hεShift
  simpa only [cmp, bridgeWholeH7Model, bridgeTorusH7Model, if_pos hε₀, bridgeNoiseCutoffCoupling] using h

/-- The growing-period law transfers to the actual weighted whole-space
Dyson kernel on the common white-noise probability space. -/
theorem whole_space_weightedH7_limit_of_growing_torus
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) (P : Measure Ω)}
    {R B K Λ D α p τ T : ℝ} (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ) (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    {coupling : ℝ} (hcoup : |coupling| ≤ Λ) (shift : ℝ → ℝ)
    (hShift : ∀ᶠ ε : ℝ in 𝓝[>] 0, |shift ε| ≤ D * bridgeGrowingPeriod ε)
    (M : ℝ → BridgeH7) (H : Ω → BridgeH7) (hH : Measurable H) :
    let N := bridgePhysicalNoiseFamily W hR hφ hSupport hB
    let g := bridgeNoiseCutoffCoupling coupling
    let Swhole := bridgeWholeH7Model α p χ coupling shift N.whole
    let Storus := bridgeTorusH7Model α p χ coupling shift N.torus
    let hSwhole := bridgeWholeH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift N.wholeMeasurable
    let hStorus := bridgeTorusH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift N.torusMeasurable
    ConvergesInLaw P (𝓝[>] 0) (X := normalizedDifference g Storus M)
      (fun ε => measurable_normalizedDifference (hStorus ε)) hH →
    ConvergesInLaw P (𝓝[>] 0) (X := normalizedDifference g Swhole M)
      (fun ε => measurable_normalizedDifference (hSwhole ε)) hH := by
  dsimp only []
  intro htorus
  let N := bridgePhysicalNoiseFamily W hR hφ hSupport hB
  exact whole_space_limit_of_growing_torus
    (bridgeWholeH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift N.wholeMeasurable)
    (bridgeTorusH7Model_measurable α (by linarith : 0 ≤ p) hχ coupling shift N.torusMeasurable) hH htorus
    (coupledMollifiedH7_tendstoInMeasure hR hB₀ hK₀ hΛ hD hφ hSupport hB hK
      N hα hp hτ hT χ hχ hχI hχSupport hcoup shift hShift)

end PAM4D
