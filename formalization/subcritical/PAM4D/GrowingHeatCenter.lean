import PAM4D.PhysicalWholeLimit
import PAM4D.BridgeConstantPotential

/-! Weighted deterministic mass-one heat centering in the growing period. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

def liftedTorusMassCenter (L β : ℝ) (z : BridgeTransferSpaceTime) : ℂ :=
  (β * (Real.exp (-(β * z.1)) * periodHeat4Real L (β * z.1) (z.2.1 - z.2.2)) : ℝ)

def wholeMassCenter (β : ℝ) (z : BridgeTransferSpaceTime) : ℂ :=
  (β * wholeMassiveHeat (β * z.1) (z.2.1 - z.2.2) : ℝ)

def liftedTorusWeightedMassCenterH7 (L α p β : ℝ) (χ : ℝ → ℝ) : BridgeH7 :=
  bridgeH7Element (bridgePhysicalCutoff α p χ (liftedTorusMassCenter L β))

theorem liftedTorusMassCenter_eq {L : ℝ} [Fact (0 < L)] (β : ℝ) (z : BridgeTransferSpaceTime) :
    liftedTorusMassCenter L β z =
      (β * torusMassiveHeat L (β * z.1) (torusProjection4 L z.2.1 - torusProjection4 L z.2.2) : ℝ) := by
  rw [liftedTorusMassCenter, torusMassiveHeat, ← torusProjection4_sub, compactTorusHeat4_projection]

private theorem liftedTorusMassCenter_measurable (L β : ℝ) : Measurable (liftedTorusMassCenter L β) := by
  have hHeat : Measurable (fun z : BridgeTransferSpaceTime =>
      periodHeat4Real L (β * z.1) (z.2.1 - z.2.2)) :=
    ((periodicHeatTransition_joint_measurable L).comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd)).ennreal_toReal
  exact Complex.continuous_ofReal.measurable.comp
    ((((measurable_const.mul measurable_fst).neg.exp).mul hHeat).const_mul β)

private theorem wholeMassCenter_measurable (β : ℝ) : Measurable (wholeMassCenter β) := by
  have hHeat : Measurable (fun z : BridgeTransferSpaceTime => wholeMassiveHeat (β * z.1) (z.2.1 - z.2.2)) :=
    wholeMassiveHeat_joint_measurable.comp
      ((measurable_const.mul measurable_fst).prodMk ((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)))
  exact Complex.continuous_ofReal.measurable.comp (hHeat.const_mul β)

private theorem centerCutoff_measurable (α p : ℝ) (hp : 0 ≤ p) {χ : ℝ → ℝ} (hχ : Measurable χ)
    {K : BridgeTransferSpaceTime → ℂ} (hK : Measurable K) :
    Measurable (bridgePhysicalCutoff α p χ K) := by
  have hw := wholeGaussianWeight_measurable α hp
  exact (hχ.comp measurable_fst).smul (((hw.comp (measurable_fst.comp measurable_snd)).mul
    (hw.comp (measurable_snd.comp measurable_snd))).smul hK)

private theorem periodicMassCenter_dyson {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x y : Space4) :
    bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (fun _ => (-1 : ℂ)) t x y =
      (Real.exp (-t) * periodHeat4Real L t (x - y) : ℝ) := by
  rw [bridgeDysonKernel_constant _ _ (periodicHeatTransition_measurable L)
    (fun hs => periodicHeatTransition_lt_top hL hs) periodicHeatTransition_pos
    (periodic_finiteBridgeMeasure_probability hL) _ ht x y]
  simp only [periodicHeatTransition, periodHeat4Real, mul_neg, mul_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]

private theorem wholeMassCenter_dyson {t : ℝ} (ht : 0 < t) (x y : Space4) :
    bridgeDysonKernel volume euclideanHeatTransition (fun _ => (-1 : ℂ)) t x y =
      (wholeMassiveHeat t (x - y) : ℂ) := by
  rw [bridgeDysonKernel_constant _ _ euclideanHeatTransition_measurable
    (fun {s} _ => euclideanHeatTransition_lt_top s) euclideanHeatTransition_pos
    euclidean_finiteBridgeMeasure_probability _ ht x y]
  simp only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _),
    wholeMassiveHeat, if_pos ht, mul_neg, mul_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]

private theorem centerCutoff_integrable_pair {L α p β τ T : ℝ} [hL : Fact (0 < L)] (hL₁ : 1 ≤ L)
    (hα : 0 < α) (hp : 1 < p) (hβ : 0 < β) (hτ : 0 < τ)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ) (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0) :
    Integrable (bridgePhysicalCutoff α p χ (liftedTorusMassCenter L β)) ∧
      Integrable (bridgePhysicalCutoff α p χ (wholeMassCenter β)) := by
  obtain ⟨K, hK, hP⟩ := periodic_dyson_positive_time_majorant
  have hTime (t : ℝ) (ht : t ∈ Icc τ T) : β * t ∈ Icc (β * τ) (β * T) :=
    ⟨mul_le_mul_of_nonneg_left ht.1 hβ.le, mul_le_mul_of_nonneg_left ht.2 hβ.le⟩
  have hTime₀ (t : ℝ) (ht : t ∈ Icc τ T) : 0 < β * t := mul_pos hβ (hτ.trans_le ht.1)
  have hOneT : ∀ _z : PAMTorus L, ‖(-1 : ℂ)‖ ≤ (1 : ℝ) := by simp
  have hOneE : ∀ z : Space4, ‖(-1 : ℂ)‖ ≤ 1 + (0 : ℝ) * ‖z‖ := by simp
  refine ⟨?_, ?_⟩
  · refine bridgePhysicalCutoff_integrable
      (C := β * ((K * ((β * τ)⁻¹ ^ 2 + 1)) * Real.exp ((β * T) * 1))) (d := 0)
      hα hp (by norm_num) hχI hSupport
      (centerCutoff_measurable α p (by linarith) hχ (liftedTorusMassCenter_measurable L β)) ?_
    intro t ht x y
    have h := hP hL₁ zero_le_one (mul_pos hβ hτ) (hTime t ht) (fun _ => (-1 : ℂ)) hOneT x y
    rw [show (fun _ : PAMTorus L => (-1 : ℂ)) ∘ torusProjection4 L = fun _ => (-1 : ℂ) from rfl,
      periodicMassCenter_dyson hL.out (hTime₀ t ht) x y] at h
    simpa only [liftedTorusMassCenter, Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      zero_mul, Real.exp_zero, mul_one] using mul_le_mul_of_nonneg_left h hβ.le
  · refine bridgePhysicalCutoff_integrable
      (C := β * (33 * ((4 * Real.pi * (β * τ)) ^ 2)⁻¹ * Real.exp (2 * (β * T) * 1))) (d := 0)
      hα hp (by norm_num) hχI hSupport
      (centerCutoff_measurable α p (by linarith) hχ (wholeMassCenter_measurable β)) ?_
    intro t ht x y
    have h := euclidean_dyson_positive_time_majorant (fun _ => (-1 : ℂ)) zero_le_one le_rfl
      (mul_pos hβ hτ) (hTime t ht) hOneE x y
    rw [wholeMassCenter_dyson (hTime₀ t ht) x y] at h
    simpa only [wholeMassCenter, Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, Real.exp_zero, mul_one] using
      mul_le_mul_of_nonneg_left h hβ.le

/-- The actual weighted infinite-volume affine center is a measurable
integrable kernel on a compact positive time window. -/
theorem wholeMassCenterCutoff_regular {α p β τ T : ℝ}
    (hα : 0 < α) (hp : 1 < p) (hβ : 0 < β) (hτ : 0 < τ)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ)
    (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0) :
    let M := bridgePhysicalCutoff α p χ (fun z =>
      ((β * wholeMassiveHeat (β*z.1) (z.2.1-z.2.2)) : ℝ))
    Measurable M ∧ Integrable M := by
  letI : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  exact ⟨centerCutoff_measurable α p (zero_le_one.trans hp.le) hχ (wholeMassCenter_measurable β),
    (centerCutoff_integrable_pair (L := 1) le_rfl hα hp hβ hτ hχ hχI hSupport).2⟩

theorem growingMassCenter_cutoff_L1_bound {α p β τ T : ℝ} (hα : 0 < α) (hp : 1 < p)
    (hβ : 0 < β) (hτ : 0 < τ) (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ) (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ z, ‖bridgePhysicalCutoff α p χ (liftedTorusMassCenter (bridgeGrowingPeriod ε) β) z -
          bridgePhysicalCutoff α p χ (wholeMassCenter β) z‖) ≤
        C * (Real.exp (-c * ε ^ (-(4 : ℝ))) + Real.exp (-c * ε ^ (-(2 * p)))) := by
  obtain ⟨C, hC, c, hc, hError⟩ := bridgeTransferWeightedDifference_cutoff_scale
    (A := 1) (b := 0) zero_le_one le_rfl hα hp (mul_pos hβ hτ) (mul_pos hβ hT)
  let C₀ := β * C.toReal * (∫ t, |χ t|)
  have hCut : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 ≤ bridgeGrowingPeriod ε :=
    bridgeGrowingPeriod_tendsto.eventually_ge_atTop _
  have hχabs : Integrable (fun t => |χ t|) := by simpa only [Real.norm_eq_abs] using hχI.norm
  have hχabs₀ : 0 ≤ ∫ t, |χ t| := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨C₀, by dsimp [C₀]; positivity, c, hc, ?_⟩
  filter_upwards [hError, self_mem_nhdsWithin, hCut] with ε hBound hε hL₁
  let L := bridgeGrowingPeriod ε
  have hε₀ : 0 < ε := hε
  letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε₀⟩
  let E₁ := Real.exp (-c * ε ^ (-(4 : ℝ)))
  let E₂ := Real.exp (-c * ε ^ (-(2 * p)))
  let F (z : BridgeTransferSpaceTime) := bridgePhysicalCutoff α p χ (liftedTorusMassCenter L β) z -
    bridgePhysicalCutoff α p χ (wholeMassCenter β) z
  let G (z : BridgeTransferSpaceTime) :=
    (wholeGaussianWeight α p z.2.1 * wholeGaussianWeight α p z.2.2) •
      (liftedTorusMassCenter L β z - wholeMassCenter β z)
  let χ₀ (t : ℝ) := ENNReal.ofReal |χ t|
  let D := ENNReal.ofReal β * (C * (ENNReal.ofReal E₁ + ENNReal.ofReal E₂))
  have hG : Measurable G := by
    have hw := wholeGaussianWeight_measurable α (by linarith : 0 ≤ p)
    exact ((hw.comp (measurable_fst.comp measurable_snd)).mul
      (hw.comp (measurable_snd.comp measurable_snd))).smul ((liftedTorusMassCenter_measurable L β).sub
        (wholeMassCenter_measurable β))
  have hFi : Integrable F := by
    obtain ⟨hP,hE⟩ := centerCutoff_integrable_pair hL₁ hα hp hβ hτ hχ hχI hSupport
    exact hP.sub hE
  have hχ₀ : Measurable χ₀ := (continuous_abs.measurable.comp hχ).ennreal_ofReal
  have hRow (t : ℝ) (ht : χ₀ t ≠ 0) :
      (∫⁻ z, ENNReal.ofReal ‖G (t, z)‖ ∂(volume : Measure Space4).prod volume) ≤ D := by
    have htI : t ∈ Icc τ T := by by_contra hn; exact ht (by simp [χ₀, hSupport t hn])
    have hPos : 0 < β * t := mul_pos hβ (hτ.trans_le htI.1)
    have hEq (z : Space4 × Space4) :
        ENNReal.ofReal ‖G (t, z)‖ = ENNReal.ofReal β *
          bridgeTransferWeightedDifference α p (fun _ : PAMTorus L => (-1 : ℂ)) (fun _ => -1) (β * t) z := by
      change ENNReal.ofReal ‖G (t, z)‖ = _
      unfold G bridgeTransferWeightedDifference
      rw [show (fun _ : PAMTorus L => (-1 : ℂ)) ∘ torusProjection4 L = fun _ => (-1 : ℂ) from rfl,
        periodicMassCenter_dyson (bridgeGrowingPeriod_pos hε₀) hPos, wholeMassCenter_dyson hPos]
      simp only [liftedTorusMassCenter, wholeMassCenter, Complex.ofReal_mul]
      rw [← mul_sub]
      have hW₁ := wholeGaussianWeight_nonneg α p z.1
      have hW₂ := wholeGaussianWeight_nonneg α p z.2
      simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
        Real.norm_of_nonneg hW₁, Real.norm_of_nonneg hW₂]
      rw [ENNReal.ofReal_mul (mul_nonneg hW₁ hW₂),
        ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_mul hW₁]
      ac_rfl
    have hTermMeas : Measurable (bridgeTransferWeightedDifference α p
        (fun _ : PAMTorus L => (-1 : ℂ)) (fun _ => -1) (β * t)) := by
      have hEq' (z : Space4 × Space4) :
          bridgeTransferWeightedDifference α p (fun _ : PAMTorus L => (-1 : ℂ)) (fun _ => -1) (β * t) z =
            ENNReal.ofReal ‖G (t, z)‖ / ENNReal.ofReal β := by
        rw [hEq, mul_comm (ENNReal.ofReal β),
          ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hβ).ne' ENNReal.ofReal_ne_top]
      rw [funext hEq']
      exact ((hG.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal).div_const _
    simp_rw [hEq]
    rw [lintegral_const_mul _ hTermMeas]
    apply mul_le_mul_left'
    exact hBound (fun _ => (-1 : ℂ)) (fun _ => (-1 : ℂ)) measurable_const measurable_const
      (fun _ => by simpa using hL₁) (fun _ => by simpa using hL₁) (fun _ _ => rfl) (β * t)
      ⟨mul_le_mul_of_nonneg_left htI.1 hβ.le, mul_le_mul_of_nonneg_left htI.2 hβ.le⟩
  have hEqNorm (z : BridgeTransferSpaceTime) : ENNReal.ofReal ‖F z‖ = χ₀ z.1 * ENNReal.ofReal ‖G z‖ := by
    have hF : F z = χ z.1 • G z := by simp only [F, G, bridgePhysicalCutoff, smul_sub]
    rw [hF]
    rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  have hInt : (∫⁻ z, ENNReal.ofReal ‖F z‖) ≤ D * ENNReal.ofReal (∫ t, |χ t|) := by
    simp_rw [hEqNorm, ofReal_integral_eq_lintegral_ofReal hχabs (.of_forall fun _ => abs_nonneg _)]
    exact cutoff_spatial_integral (volume : Measure ℝ) (fun z => ENNReal.ofReal ‖G z‖)
      hG.norm.ennreal_ofReal χ₀ hχ₀ D hRow
  have hDFin : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hDFin ENNReal.ofReal_lt_top).ne hInt
  rw [← ofReal_integral_eq_lintegral_ofReal hFi.norm (.of_forall fun _ => norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hχabs₀] at h
  dsimp only [D] at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  exact h.trans_eq (by dsimp only [C₀, E₁, E₂]; ring)

/-- Replacing the lifted torus heat centering by its whole-space counterpart
is negligible at the manuscript's fluctuation scale. -/
theorem tendsto_growingMassCenterH7_scaled {α p β τ T : ℝ} (hα : 0 < α) (hp : 1 < p)
    (hβ : 0 < β) (hτ : 0 < τ) (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ)
    (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0) (coupling : ℝ) :
    Tendsto (fun ε : ℝ => (bridgeNoiseCutoffCoupling coupling ε)⁻¹ •
      (liftedTorusWeightedMassCenterH7 (bridgeGrowingPeriod ε) α p β χ -
        wholeWeightedMassCenterH7 α p β χ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, c, hc, hL1⟩ := growingMassCenter_cutoff_L1_bound hα hp hβ hτ hT hχ hχI hSupport
  let B := Real.sqrt (∫ ξ : BridgeTransferFrequency, negativeSobolevWeight 7 ξ)
  let R (ε : ℝ) := (Real.sqrt |Real.log ε| / |coupling|) *
    (B * (C * (Real.exp (-c * ε ^ (-(4 : ℝ))) + Real.exp (-c * ε ^ (-(2 * p))))))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hRate : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    convert (tendsto_normalized_fk_error coupling hc hp).const_mul (B * C) using 1
    · ext ε
      dsimp [R]
      ring
    · simp
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hLarge := bridgeGrowingPeriod_tendsto.eventually_ge_atTop (1 : ℝ)
  have hp₀ : 0 ≤ p := by linarith
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRate
  filter_upwards [hL1, hSmall, hLarge, self_mem_nhdsWithin] with ε hBound hε₁ hL₁ hε
  have hε₀ : 0 < ε := hε
  let L := bridgeGrowingPeriod ε
  letI : Fact (0 < L) := ⟨bridgeGrowingPeriod_pos hε₀⟩
  let Ftor := bridgePhysicalCutoff α p χ (liftedTorusMassCenter L β)
  let Fwhole := bridgePhysicalCutoff α p χ (wholeMassCenter β)
  have hmTor : Measurable Ftor :=
    centerCutoff_measurable α p hp₀ hχ (liftedTorusMassCenter_measurable L β)
  have hmWhole : Measurable Fwhole := centerCutoff_measurable α p hp₀ hχ (wholeMassCenter_measurable β)
  obtain ⟨hiTor, hiWhole⟩ := centerCutoff_integrable_pair hL₁ hα hp hβ hτ hχ hχI hSupport
  change ‖(bridgeNoiseCutoffCoupling coupling ε)⁻¹ • (bridgeH7Element Ftor - bridgeH7Element Fwhole)‖ ≤ R ε
  have hScale : ‖(bridgeNoiseCutoffCoupling coupling ε)⁻¹‖ = Real.sqrt |Real.log ε| / |coupling| := by
    rw [bridgeNoiseCutoffCoupling, inv_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonpos (Real.log_nonpos hε₀.le hε₁.le)]
  rw [norm_smul, hScale, ← bridgeH7Element_sub hmTor hmWhole hiTor hiWhole]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  exact (bridgeH7Element_norm_le _ (hmTor.sub hmWhole)).trans
    ((bridgeTransferH7Norm_le_L1 _ (hiTor.sub hiWhole)).trans (mul_le_mul_of_nonneg_left hBound hB))

set_option synthInstance.maxHeartbeats 80000 in
/-- Weak convergence with the physical lifted torus centering implies
weak convergence with the whole-space centering on the same samples. -/
theorem ConvergesInLaw.of_liftedTorusMassCenter {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {α p β τ T : ℝ} (hα : 0 < α) (hp : 1 < p)
    (hβ : 0 < β) (hτ : 0 < τ) (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ)
    (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0) (coupling : ℝ)
    {S : ℝ → Ω → BridgeH7} {H : Ω → BridgeH7}
    (hS : ∀ ε, Measurable (S ε)) {hH : Measurable H}
    (h : ConvergesInLaw P (𝓝[>] 0)
      (X := normalizedDifference (bridgeNoiseCutoffCoupling coupling) S
        (fun ε => liftedTorusWeightedMassCenterH7 (bridgeGrowingPeriod ε) α p β χ))
        (fun ε => measurable_normalizedDifference (hS ε)) hH) :
    ConvergesInLaw P (𝓝[>] 0)
      (X := normalizedDifference (bridgeNoiseCutoffCoupling coupling) S
        (fun _ => wholeWeightedMassCenterH7 α p β χ))
        (fun ε => measurable_normalizedDifference (hS ε)) hH := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : SecondCountableTopology WholeGaussianH7Part := inferInstance
  apply h.of_tendstoInMeasure (fun ε => measurable_normalizedDifference (hS ε))
  intro δ hδ
  have hD := (tendsto_growingMassCenterH7_scaled hα hp hβ hτ hT hχ hχI hSupport coupling).norm
  rw [norm_zero] at hD
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hD.eventually (Iio_mem_nhds hδ)] with ε hε
  have hEq (ω : Ω) : dist
      (normalizedDifference (bridgeNoiseCutoffCoupling coupling) S
        (fun _ => wholeWeightedMassCenterH7 α p β χ) ε ω)
      (normalizedDifference (bridgeNoiseCutoffCoupling coupling) S
        (fun e => liftedTorusWeightedMassCenterH7 (bridgeGrowingPeriod e) α p β χ) ε ω) =
    ‖(bridgeNoiseCutoffCoupling coupling ε)⁻¹ •
      (liftedTorusWeightedMassCenterH7 (bridgeGrowingPeriod ε) α p β χ - wholeWeightedMassCenterH7 α p β χ)‖ := by
    simp only [dist_eq_norm, normalizedDifference, ← smul_sub]
    congr 2
    abel
  simp only [hEq, not_le_of_gt hε, setOf_false, measure_empty]

end PAM4D
