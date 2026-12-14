import FixedMass.PhysicalTerminalFourierEnvelope

/-! The ordinary D₂ flow supplies the polynomial centered-mode
envelope required by smooth Fourier truncation. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem eventually_centered_ordinary_fourier_mode_envelope
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε * φ.radius ≤ A * terminalPhysicalRadius ε)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hTail : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw P L (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) (v : ℂ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε) 0
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε p) 0 0
    let g (ε : ℝ) := coupling strength ε
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2) cutoffFilter (𝓝 v) →
    ∀ᶠ ε in cutoffFilter, ∀ k l : Grid 4,
      (α * (r ε)^2) * (squareSum (periodicFrequency 1 k) + squareSum (periodicFrequency 1 l)) ≤ 1 →
      let Y (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε p) k l
      MemLp Y 2 (μ ε) ∧
      (∫ p, ‖Y p - (∫ ω, Y ω ∂μ ε)‖ ∂μ ε) ≤
        (1 + Real.exp 2 * (‖v‖ + 1 + (torusCovarianceEndpointLipschitzConstant ![k,-k] ![l,-l] : ℝ)))/2 := by
  intro μ r hr V X g hVar
  let b (_ : Fin 2) := false
  obtain ⟨C,_hC,hMoment⟩ := exists_physical_terminal_relative_covariance_firstMoment_of_rough
    hm hδ hα hα₁ hA hc hstrength hBclamp hk₀ e b φ W n q counterterm hReach hGap hTail
  have hVarBound := (Metric.tendsto_nhds.mp hVar) 1 zero_lt_one
  have hMomentRate := (tendsto_terminalRadius_single_log_weight (2*k₀+20)).const_mul C
  rw [mul_zero] at hMomentRate
  have hMomentBound := hMomentRate.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hGap,hπ,hSmall,self_mem_nhdsWithin,hVarBound,hMomentBound,hMoment,
    coupling_eventually_pos_real_cutoff hstrength] with ε hGap' hπ' hSmall' hε hVar' hM' hMom hg
  intro k l ha Y
  let ht := mul_pos hα (sq_pos_of_pos (hr ε))
  let F := physicalRelativeCumulant (μ ε) ht (fun _ : Fin 2 ↦ V ε) e
  let M := ∫ z : Fin 3 → UnitTorus, ‖F z‖ * ∑ i, ‖z i‖
  let D := (torusCovarianceEndpointLipschitzConstant ![k,-k] ![l,-l] : ℝ)
  letI : IsProbabilityMeasure (μ ε) := physicalScreeningProductLaw_isProbabilityMeasure P _ _
  have hVM (f : UnitTorusL2) : Measurable (fun p ↦ V ε p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos (hr ε) 2) hBclamp strength ε (counterterm ε) (q ε) 0 f
  have hConj : ∀ᵐ p ∂μ ε, ∀ f, unitTorusL2Conjugation (V ε p f) = V ε p (unitTorusL2Conjugation f) :=
    hGap'.mono fun p hp f ↦ physicalMixedVZOperators_conjugation_commutes φ W hm hδ (hr ε) hBclamp
      strength ε (counterterm ε) (q ε) p 0 f hp
  obtain ⟨hLp,hI,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα (hr ε) hBclamp hε
    (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) b
    (by simp : 0 < Fintype.card (Fin 2)) hGap'
  have hLp' : MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin (n ε) → UnitTorusCandidate)) ↦
      physicalHeatSmoothedKernel ht (V ε z.2) z.1) 2 (((volume : Measure UnitTorus).prod volume).prod (μ ε)) := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hLp 0
  have hSta (a : UnitTorus) (z : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant (μ ε) ht (fun _ : Fin 2 ↦ V ε) ((a + ·) ∘ z) =
        physicalHeatCumulant (μ ε) ht (fun _ : Fin 2 ↦ V ε) z :=
    physicalMixedVZCumulant_translate_slots ht φ W m ((r ε)^2) hm (pow_pos (hr ε) 2) hBclamp hε
      strength (counterterm ε) (logCutoff ε) (q ε) (fun _ ↦ 0) z a
  have h := integral_norm_centered_normalized_fourierMode_le (g := g ε) ht (V ε) k l e ha hVM hConj hLp'
    (measurable_physicalHeatCumulant (μ ε) ht (fun _ : Fin 2 ↦ V ε) (fun _ ↦ hVM)) hI hSta hMom.1
  refine ⟨memLp_normalized_torusOperatorKernelCoeff_of_heat ht (V ε) k l hVM hConj hLp',h.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add_left
  rw [mul_one]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hD : 0 ≤ D := NNReal.coe_nonneg _
  have hgi : 0 ≤ (g ε ^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hBound₁ : (g ε^2)⁻¹ * ‖∫ z, F z‖ ≤ ‖v‖+1 := by
    have hMass := integral_physicalRelativeOrdinaryCumulant_eq_testedVariance hm hδ hα (hr ε) hBclamp hε
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) e hGap'
    change (∫ z, F z) = physicalTestedCovariance (μ ε) (X ε) (X ε) at hMass
    rw [hMass]
    rw [dist_eq_norm] at hVar'
    have hN := (norm_sub_norm_le _ v).trans hVar'.le
    have hQ : ‖physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2‖ ≤ ‖v‖+1 := by linarith
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_eq_mul_inv,mul_comm] at hQ
    exact hQ
  have hBound₂ : (g ε^2)⁻¹*M ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hMom.2 hgi).trans ?_
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hg.ne'),one_mul]
    exact hM'
  change (g ε^2)⁻¹ * (‖∫ z, F z‖ + D*M) ≤ ‖v‖+1+D
  rw [mul_add,mul_left_comm _ D]
  exact add_le_add hBound₁ ((mul_le_mul_of_nonneg_left hBound₂ hD).trans_eq (mul_one D))

end FixedMass
