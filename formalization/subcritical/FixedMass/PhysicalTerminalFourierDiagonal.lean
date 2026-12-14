import FixedMass.PhysicalTerminalMixedMassBridge

/-! The covariance diagonal on Fourier coefficients is exactly the
frequency-conservation Kronecker rule. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalFourierDiagonal_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem torusOperatorModeFn_unit_frequency_add (k l : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (k+l) x = torusOperatorModeFn 1 k x * torusOperatorModeFn 1 l x := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,
    fourier_add,Finset.prod_mul_distrib]

theorem torusOperatorModeFn_unit_neg (k : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (-k) x = conj (torusOperatorModeFn 1 k x) := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.neg_apply,
    fourier_neg,map_prod]

theorem integral_torusOperatorModeFn_unit (k : Grid 4) :
    (∫ x, torusOperatorModeFn 1 k x) = if k = 0 then (1 : ℂ) else 0 := by
  classical
  rw [← integral_congr_ae (torusOperatorMode_coe (L := 1) k), unitTorus_integral_eq_inner_zeroMode]
  have h := orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1) (0 : Grid 4) k
  simpa only [eq_comm] using h

theorem integral_torusCovarianceEndpointTest_diag (k l : Fin 2 → Grid 4) :
    (∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k l i x) =
      if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0 := by
  classical
  have h (x : UnitTorus) :
      (∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k l i x) =
        torusOperatorModeFn 1 (l 0 + l 1 - (k 0 + k 1)) x := by
    rw [← Finset.univ_product_univ,Finset.prod_product,Fin.prod_univ_two]
    simp only [Fintype.prod_bool,torusCovarianceEndpointTest,if_true,Bool.false_eq_true,if_false,sub_eq_add_neg,
      ← torusOperatorModeFn_unit_neg]
    rw [← torusOperatorModeFn_unit_frequency_add, ← torusOperatorModeFn_unit_frequency_add,
      ← torusOperatorModeFn_unit_frequency_add]
    congr 1
    abel
  simp_rw [h]
  simpa only [sub_eq_zero] using integral_torusOperatorModeFn_unit (l 0 + l 1 - (k 0 + k 1))

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_mixed_FourierCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m B strength δ α Aclip c₀ γ N₀ reach c : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hB : 0 ≤ B) (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hClipPos : 0 < Aclip) (hc₀ : 0 < c₀)
    (hγ : 0 < γ) (hReach₀ : 0 ≤ reach) (hc : 0 < c) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (I : ∀ ε, Fin (n ε) → ℝ)
    (counterterm : ℝ → ℝ) (e : Fin 2 × Bool ≃ Fin 4) (k l : Fin 2 → Grid 4)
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
    (hGap : ∀ᶠ ε in cutoffFilter, ∀ (k : Fin (n ε) → ℕ) (x : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts (q ε) k x
      let U := constantGaussianScreeningInitial hB strength ε (counterterm ε) noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ ((A b).operator t))
    (hResponse : Tendsto (fun ε ↦
      let U := clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let A := physicalScreeningOnProduct m hm U (q ε)
      ∫ p, physicalTerminalConstantMarked m (terminalPhysicalRadius ε ^ 2) hm
        (pow_pos (terminalPhysicalRadius_pos ε) 2) A p
        ∂physicalScreeningProductLaw P (logCutoff ε) (q ε)) cutoffFilter (𝓝 (responseFlow strength 1)))
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε * φ.radius ≤ reach * terminalPhysicalRadius ε)
    (hTail : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw P L (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) :
    Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε (counterterm ε) (q ε)
      uvOrderedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
        (fun i p ↦ (coupling strength ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V i p) (k i) (l i)))
      cutoffFilter (𝓝 (((beta strength)⁻¹ : ℝ) * (if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0))) := by
  have hrMass : ∀ᶠ ε in cutoffFilter, (terminalPhysicalRadius ε)^2*m ≤ 1 := by
    have h := (tendsto_terminalPhysicalRadius_zero.pow 2).mul_const m
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] at h
    exact h.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hFinal : ∀ᶠ ε in cutoffFilter,
      terminalPhysicalRadius ε = finalRadius (logCutoff ε) ∧ (terminalPhysicalRadius ε)^2*m ≤ 1 := by
    filter_upwards [terminalLogScale_eventually_eq,hrMass] with ε hε hM
    exact ⟨congrArg finalRadius hε,hM⟩
  have hMass := tendsto_physical_terminal_mixed_constant_covariance hm hB hstrength hcrit hδ hClipPos hc₀ hγ
    φ W n q I terminalPhysicalRadius counterterm terminalPhysicalRadius_pos e hFinal
    hCount hBudget hδStages hClip hRare hGap hResponse
  have hGap' : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p) := by
    filter_upwards [hGap,self_mem_nhdsWithin] with ε hε hPos
    exact ae_physicalWhiteNoiseTerminal_gap_of_supported_history hm (terminalPhysicalRadius_pos ε)
      hB hPos (counterterm ε) (logCutoff ε) (q ε) φ W hε
  have h := tendsto_physical_terminal_mixed_modeCovariance_of_rough_and_real_constantMass hm hδ hα hα₁
    hReach₀ hc hstrength hB hk₀ e k l φ W n q counterterm hReach hGap' hTail ((beta strength)⁻¹) hMass
  simpa only [integral_torusCovarianceEndpointTest_diag] using h

end FixedMass
