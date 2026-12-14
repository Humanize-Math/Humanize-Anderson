import PAM4D.PeriodLiftTorusH7

/-! Conversion from the angular frequency convention of the compact
operator kernel to the Euclidean Fourier convention of BridgeH7. -/

open Function MeasureTheory VectorFourier
open scoped BigOperators ENNReal SchwartzMap InnerProductSpace

noncomputable section

namespace PAM4D

def periodLiftAngularFrequency (ξ : WholeFrequency9) : ℝ × Coordinates 8 :=
  let z := periodLiftFrequencySplit ξ
  (2 * Real.pi * z.1, (2 * Real.pi) • z.2)

theorem periodLiftAngularSpaceTimeFourier_measurable {f : ℝ × Coordinates 8 → ℂ}
    (hf : Measurable f) :
    Measurable (fun z : ℝ × Coordinates 8 => periodLiftAngularSpaceTimeFourier f z.1 z.2) := by
  have hC : Continuous (fun q : (ℝ × Coordinates 8) × (ℝ × Coordinates 8) =>
      Complex.exp (↑(-(q.1.1*q.2.1)) * Complex.I) * periodLiftCharacter (-q.1.2) q.2.2) := by
    unfold periodLiftCharacter
    fun_prop
  have hI : Measurable (fun q : (ℝ × Coordinates 8) × (ℝ × Coordinates 8) =>
      Complex.exp (↑(-(q.1.1*q.2.1)) * Complex.I) *
        (periodLiftCharacter (-q.1.2) q.2.2 * f q.2)) := by
    simp only [← mul_assoc]
    exact hC.measurable.mul (hf.comp measurable_snd)
  exact (hI.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).prod volume)).measurable

theorem periodLiftAngularFrequency_lintegral (G : ℝ × Coordinates 8 → ℝ≥0∞)
    (hG : Measurable G) :
    (∫⁻ ξ : WholeFrequency9, G (periodLiftAngularFrequency ξ)) =
      (ENNReal.ofReal ((2*Real.pi)^ (9 : ℕ)))⁻¹ *
        (∫⁻ z : ℝ × Coordinates 8, G z ∂((volume : Measure ℝ).prod volume)) := by
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let b := EuclideanSpace.measurableEquiv (Fin 9)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 9 => ℝ) (0 : Fin 9)
  let S : Coordinates 9 →ₗ[ℝ] Coordinates 9 := c • LinearMap.id
  have hSm : Measurable S := by
    change Measurable (fun x : Coordinates 9 => c • x)
    fun_prop
  have hEq (ξ : WholeFrequency9) : periodLiftAngularFrequency ξ = e (S (b ξ)) := rfl
  simp_rw [hEq]
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 9)).lintegral_map_equiv
    (fun z => G (e (S z))) b]
  have hGe : Measurable (fun z : Coordinates 9 => G (e z)) := hG.comp e.measurable
  rw [← lintegral_map hGe hSm]
  have hdet : LinearMap.det S = c ^ (9 : ℕ) := by
    simp [S, LinearMap.det_smul, Coordinates, Module.finrank_pi]
  have hDet0 : LinearMap.det S ≠ 0 := by rw [hdet]; exact pow_ne_zero _ hc.ne'
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hDet0,
    lintegral_smul_measure, hdet, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _)),
    ENNReal.ofReal_inv_of_pos (pow_pos hc _),
    ← (volume_preserving_piFinSuccAbove (fun _ : Fin 9 => ℝ) (0 : Fin 9)).lintegral_map_equiv G e]
  rfl

theorem periodLiftAngularFrequency_measurable : Measurable periodLiftAngularFrequency := by
  have hC : Continuous (fun z : ℝ × Coordinates 8 => (2 * Real.pi * z.1,(2 * Real.pi) • z.2)) := by
    fun_prop
  exact hC.measurable.comp periodLiftFrequencySplit.measurable

theorem periodLiftAngularFrequency_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving periodLiftAngularFrequency volume
      ((volume : Measure ℝ).prod volume) := by
  refine ⟨periodLiftAngularFrequency_measurable, Measure.AbsolutelyContinuous.mk fun s hs hNull => ?_⟩
  rw [Measure.map_apply periodLiftAngularFrequency_measurable hs, ← lintegral_indicator_one
    (periodLiftAngularFrequency_measurable hs)]
  have he (ξ : WholeFrequency9) :
      (periodLiftAngularFrequency ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) ξ =
        s.indicator (fun _ => (1 : ℝ≥0∞)) (periodLiftAngularFrequency ξ) := by
    by_cases h : periodLiftAngularFrequency ξ ∈ s <;> simp [h]
  change (∫⁻ ξ : WholeFrequency9,
    (periodLiftAngularFrequency ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) ξ) = 0
  simp_rw [he]
  rw [periodLiftAngularFrequency_lintegral _ (measurable_const.indicator hs)]
  change _ * (∫⁻ z : ℝ × Coordinates 8, s.indicator 1 z ∂((volume : Measure ℝ).prod volume)) = 0
  rw [lintegral_indicator_one hs, hNull, mul_zero]

theorem periodLiftAngularFrequency_lintegral_ae {G : ℝ × Coordinates 8 → ℝ≥0∞}
    (hG : AEMeasurable G ((volume : Measure ℝ).prod volume)) :
    (∫⁻ ξ : WholeFrequency9, G (periodLiftAngularFrequency ξ)) =
      (ENNReal.ofReal ((2*Real.pi)^ (9 : ℕ)))⁻¹ *
        (∫⁻ z : ℝ × Coordinates 8, G z ∂((volume : Measure ℝ).prod volume)) := by
  calc
    _ = ∫⁻ ξ : WholeFrequency9, hG.mk G (periodLiftAngularFrequency ξ) :=
      lintegral_congr_ae (periodLiftAngularFrequency_quasiMeasurePreserving.ae_eq hG.ae_eq_mk)
    _ = _ := by
      rw [periodLiftAngularFrequency_lintegral _ hG.measurable_mk,
        lintegral_congr_ae hG.ae_eq_mk]

theorem periodLiftWeightedAngular_eq_bridgeFourier (f : ℝ × Coordinates 8 → ℂ)
    (ξ : WholeFrequency9) :
    bridgeTransferFourier (f ∘ periodLiftBridgeJoin) ξ =
      periodLiftAngularSpaceTimeFourier f (periodLiftAngularFrequency ξ).1
        (periodLiftAngularFrequency ξ).2 := by
  let c := 2*Real.pi
  let a := periodLiftAngularFrequency ξ
  unfold periodLiftAngularSpaceTimeFourier
  change _ = ∫ z : ℝ × Coordinates 8, Complex.exp (↑(-(a.1*z.1)) * Complex.I) *
    (periodLiftCharacter (-a.2) z.2 * f z)
  rw [← periodLiftBridgeJoin_measurePreserving.integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  change Complex.exp (-(↑(c * (ξ 0 * z.1 +
      (∑ j : Fin 4, ξ ((Fin.castAdd 4 j).succ) * z.2.1 j) +
      ∑ j : Fin 4, ξ ((Fin.natAdd 4 j).succ) * z.2.2 j)) : ℂ) * Complex.I) *
      f (periodLiftBridgeJoin z) =
    Complex.exp (↑(-(c * ξ 0 * z.1)) * Complex.I) *
      (periodLiftCharacter (-(c • (periodLiftFrequencySplit ξ).2))
        (periodLiftEndpointJoin ℝ z.2) * f (periodLiftBridgeJoin z))
  rw [← mul_assoc, periodLiftCharacter, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_neg]
  congr 4
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, periodLiftFrequencySplit_snd,
    periodLiftEndpointJoin_castAdd, periodLiftEndpointJoin_natAdd, neg_mul,
    Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem periodLiftH7Damp_norm_sq (σ : ℝ) (u : Coordinates 8) :
    ‖periodLiftH7Damp σ u‖ ^ 2 = (periodLiftSpaceTimeBase σ u) ^ (-7 : ℝ) := by
  have h : 0 ≤ periodLiftSpaceTimeBase σ u := by unfold periodLiftSpaceTimeBase bracketSq; positivity
  rw [periodLiftH7Damp, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← pow_mul, mul_comm (7 : ℕ), pow_mul, inv_pow, Real.sq_sqrt h, Real.rpow_neg h, inv_pow]
  congr 1
  exact (Real.rpow_natCast (periodLiftSpaceTimeBase σ u) 7).symm

private theorem periodLiftAngularFrequency_base (ξ : WholeFrequency9) :
    periodLiftSpaceTimeBase (periodLiftAngularFrequency ξ).1 (periodLiftAngularFrequency ξ).2 =
      1 + (2*Real.pi)^2 * ‖ξ‖^2 := by
  have hN : ‖ξ‖^2 = (ξ 0)^2 + ∑ j : Fin 8, (ξ j.succ)^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 9 => ℝ), Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs]
  unfold periodLiftAngularFrequency periodLiftSpaceTimeBase bracketSq
  rw [hN]
  simp only [periodLiftFrequencySplit_fst, periodLiftFrequencySplit_snd, Pi.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
  ring

theorem periodLiftAngular_weight_compare (ξ : WholeFrequency9) :
    negativeSobolevWeight 7 ξ ≤ (2*Real.pi)^ (14 : ℕ) *
      ‖periodLiftH7Damp (periodLiftAngularFrequency ξ).1 (periodLiftAngularFrequency ξ).2‖ ^ 2 := by
  let c := 2*Real.pi
  have hc : 1 ≤ c := by dsimp [c]; linarith [Real.one_le_pi_div_two]
  let a := 1+‖ξ‖^2
  let b := 1+c^2*‖ξ‖^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc₂ : 1 ≤ c^2 := one_le_pow₀ hc
  have hab : b ≤ c^2*a := by dsimp [a,b]; nlinarith only [hc₂]
  rw [periodLiftH7Damp_norm_sq, periodLiftAngularFrequency_base]
  change a ^ (-7 : ℝ) ≤ c^ (14 : ℕ) * b ^ (-7 : ℝ)
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  have hpow (x : ℝ) : x ^ (7 : ℝ) = x ^ (7 : ℕ) := Real.rpow_natCast x 7
  rw [hpow, hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hab 7) (inv_nonneg.mpr (pow_nonneg ha.le _))).trans_eq ?_
  rw [mul_pow, ← pow_mul]
  field_simp [ha.ne']

theorem periodLiftH7Damp_measurable :
    Measurable (fun z : ℝ × Coordinates 8 => periodLiftH7Damp z.1 z.2) := by
  unfold periodLiftH7Damp periodLiftSpaceTimeBase bracketSq
  fun_prop

/-- In physical Euclidean coordinates, the literal weighted period
lift is bounded in the same H⁻⁷ norm as the whole-space comparison. -/
theorem periodLiftTorusWeightedBridgeH7_energy_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
      {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K)
      {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t), Integrable M →
        (∫⁻ ξ : WholeFrequency9, ENNReal.ofReal
            (negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier
              ((fun z => η z.2 * periodLiftTorusKernelTime L K z) ∘ periodLiftBridgeJoin) ξ‖ ^ 2)) ≤
          C * ∫⁻ z, ENNReal.ofReal
            (‖torusTimeH7Coord L (fun t => torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)) z‖ ^ 2)
            ∂torusResidualFrequencyMeasure := by
  obtain ⟨B,hB,h⟩ := periodLiftTorusWeightedAngularH7_energy_bound η
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let D := ENNReal.ofReal (c^ (14 : ℕ)) * (ENNReal.ofReal (c^ (9 : ℕ)))⁻¹
  have hD₁ : (ENNReal.ofReal (c^ (9 : ℕ)))⁻¹ < ∞ := by
    rw [ENNReal.inv_lt_top]
    exact ENNReal.ofReal_pos.mpr (pow_pos hc _)
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD₁
  refine ⟨D*B,ENNReal.mul_lt_top hD hB,?_⟩
  intro L hL₀ hL K hK M hM hI
  let F (z : ℝ × Coordinates 8) := η z.2 * periodLiftTorusKernelTime L K z
  let G (z : ℝ × Coordinates 8) := ENNReal.ofReal (‖periodLiftTorusWeightedAngularH7 L η K z‖ ^ 2)
  have hF : Measurable F := (η.continuous.measurable.comp measurable_snd).mul
    (periodLiftTorusKernelTime_measurable hK)
  have hG : Measurable G := ((periodLiftH7Damp_measurable.mul
    (periodLiftAngularSpaceTimeFourier_measurable hF)).norm.pow_const 2).ennreal_ofReal
  have hpt (ξ : WholeFrequency9) :
      ENNReal.ofReal (negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier (F ∘ periodLiftBridgeJoin) ξ‖ ^ 2) ≤
        ENNReal.ofReal (c^ (14 : ℕ)) * G (periodLiftAngularFrequency ξ) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hc.le _)]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ c ^ (14 : ℕ) * ‖periodLiftH7Damp (periodLiftAngularFrequency ξ).1 (periodLiftAngularFrequency ξ).2 *
      periodLiftAngularSpaceTimeFourier F (periodLiftAngularFrequency ξ).1 (periodLiftAngularFrequency ξ).2‖ ^ 2
    rw [periodLiftWeightedAngular_eq_bridgeFourier]
    simp only [norm_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (periodLiftAngular_weight_compare ξ) (sq_nonneg _)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, periodLiftAngularFrequency_lintegral G hG, ← mul_assoc]
  exact (mul_le_mul_left' (h hL hK hM hI) D).trans_eq (by simp only [D, mul_assoc])

def periodLiftTorusWeightedBridgeKernel (L : ℝ) (η : Coordinates 8 → ℂ)
    (K : ℝ × (PAMTorus L × PAMTorus L) → ℂ) : BridgeTransferSpaceTime → ℂ :=
  (fun z => η z.2 * periodLiftTorusKernelTime L K z) ∘ periodLiftBridgeJoin

theorem periodLiftTorusWeightedBridgeKernel_measurable {L : ℝ} [Fact (0 < L)]
    {η : Coordinates 8 → ℂ} (hη : Measurable η)
    {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K) :
    Measurable (periodLiftTorusWeightedBridgeKernel L η K) :=
  ((hη.comp measurable_snd).mul (periodLiftTorusKernelTime_measurable hK)).comp
    periodLiftBridgeJoin.measurable

private theorem periodLiftTorusBridgeH7Norm_eq_energy (f : BridgeTransferSpaceTime → ℂ)
    (hFourier : Measurable (bridgeTransferFourier f)) :
    bridgeTransferH7Norm f = Real.sqrt
      (∫⁻ ξ : WholeFrequency9, ENNReal.ofReal
        (negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2)).toReal := by
  have hw : Measurable (negativeSobolevWeight (E := WholeFrequency9) 7) := by
    unfold negativeSobolevWeight
    fun_prop
  have hn (ξ : WholeFrequency9) : 0 ≤ negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2 := by
    unfold negativeSobolevWeight
    positivity
  unfold bridgeTransferH7Norm
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hn) (hw.mul (hFourier.norm.pow_const 2)).aestronglyMeasurable]

/-- The literal weighted periodic lift, realized as an actual measurable
whole-space H⁻⁷ element, is bounded by the compact H⁻⁷ element. -/
theorem periodLiftTorusWeightedBridgeH7_norm_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
      {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K)
      {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t) (hI : Integrable M),
      let F (t : ℝ) := torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)
      let hF := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable
        (periodLiftTorusOperator_stronglyMeasurable hK hM)
      ‖bridgeH7Element (periodLiftTorusWeightedBridgeKernel L η K)‖ ≤
        C * ‖(torusTimeH7Coord_memLp L hF (periodLiftTorusOperator_timeH5_integrable hL hK hM hI)).toLp
          (torusTimeH7Coord L F)‖ := by
  obtain ⟨C,hC,h⟩ := periodLiftTorusWeightedBridgeH7_energy_bound η
  refine ⟨Real.sqrt C.toReal, Real.sqrt_nonneg _,?_⟩
  intro L hL₀ hL K hK M hM hI F hF
  let Δ := torusTimeH7Coord L F
  let μ := torusResidualFrequencyMeasure
  let hΔ : MemLp Δ 2 μ := torusTimeH7Coord_memLp L hF (periodLiftTorusOperator_timeH5_integrable hL hK hM hI)
  let X := hΔ.toLp Δ
  let E := ∫⁻ z, ENNReal.ofReal (‖Δ z‖ ^ 2) ∂μ
  have hEI : E < ∞ := by
    have hSq := (memLp_two_iff_integrable_sq_norm hΔ.aestronglyMeasurable).mp hΔ
    exact (lintegral_mono fun z => Real.ofReal_le_enorm (‖Δ z‖ ^ 2)).trans_lt
      (hasFiniteIntegral_iff_enorm.mp hSq.hasFiniteIntegral)
  have hE : E.toReal = ‖X‖ ^ 2 := by
    rw [← complexL2_integral_norm_sq X]
    have hm : Measurable Δ := torusTimeH7Coord_measurable L hF
    rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg ‖Δ z‖)
      (hm.norm.pow_const 2).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hΔ.coeFn_toLp] with z hz
    rw [show X z = Δ z from hz]
  let f := periodLiftTorusWeightedBridgeKernel L η K
  have hf : Measurable f := periodLiftTorusWeightedBridgeKernel_measurable η.continuous.measurable hK
  have hfFourier : Measurable (bridgeTransferFourier f) := by
    let f₀ (z : ℝ × Coordinates 8) := η z.2 * periodLiftTorusKernelTime L K z
    change Measurable (fun ξ => bridgeTransferFourier (f₀ ∘ periodLiftBridgeJoin) ξ)
    simp_rw [periodLiftWeightedAngular_eq_bridgeFourier]
    have hf₀ : Measurable f₀ := (η.continuous.measurable.comp measurable_snd).mul
      (periodLiftTorusKernelTime_measurable hK)
    have hC : Continuous (fun z : ℝ × Coordinates 8 => (2 * Real.pi * z.1,(2 * Real.pi) • z.2)) := by
      fun_prop
    have hfq : Measurable periodLiftAngularFrequency := hC.measurable.comp periodLiftFrequencySplit.measurable
    change Measurable ((fun z : ℝ × Coordinates 8 => periodLiftAngularSpaceTimeFourier f₀ z.1 z.2) ∘
      periodLiftAngularFrequency)
    exact (periodLiftAngularSpaceTimeFourier_measurable hf₀).comp hfq
  have hBound := ENNReal.toReal_mono (ENNReal.mul_lt_top hC hEI).ne (h hL hK hM hI)
  refine (bridgeH7Element_norm_le f hf).trans ?_
  rw [periodLiftTorusBridgeH7Norm_eq_energy f hfFourier]
  change _ ≤ Real.sqrt C.toReal * ‖X‖
  rw [← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_mul ENNReal.toReal_nonneg]
  apply Real.sqrt_le_sqrt
  simpa only [ENNReal.toReal_mul, hE, f, periodLiftTorusWeightedBridgeKernel] using hBound

end PAM4D
