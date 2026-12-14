import FixedMass.PhysicalTerminalNormalizedMean
import FixedMass.PhysicalTerminalSmoothMeanWeights
import FixedMass.PhysicalTerminalLowMeanDiagonal

/-! Zero-mode tuning controls the whole terminal low-source mean. The
frequency bound uses the Green multiplier and needs only an L² source. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalLowMeanLimit_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_normalized_lowMean_of_weighted
    {m δ α strength B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hstrength : 0 < strength) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (F : UnitTorusL2) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let ht (ε : ℝ) := mul_pos hα (sq_pos_of_pos (hr ε))
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hB strength ε (counterterm ε) (q ε)
    let E (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) :=
      torusOperatorKernelCoeff (V ε 0 p) 0 0
    let A (ε : ℝ) (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel (ht ε) (V ε 0 p) (0,x) ∂μ ε).re
    let g (ε : ℝ) := coupling strength ε
    let U (ε : ℝ) := bareGreen m hm (terminalLowProjection ((r ε)^2) F)
    (∀ᶠ ε in cutoffFilter, (∫ p, E ε p ∂μ ε).re = 0) →
    (∀ᶠ ε in cutoffFilter, Integrable (fun x ↦ |A ε x| * ‖x‖^2)) →
    Tendsto (fun ε ↦ (∫ x, |A ε x| * ‖x‖^2) / g ε) cutoffFilter (𝓝 0) →
    Tendsto (fun ε ↦ ∫ p, (g ε : ℂ)⁻¹ * ⟪U ε,V ε 0 p (U ε)⟫_ℂ ∂μ ε) cutoffFilter (𝓝 0) := by
  intro μ r hr ht V E A g U hZero hAI hDecay
  let R (ε : ℝ) := (∫ x, |A ε x| * ‖x‖^2)/g ε
  let K := Real.exp (2*α)*(8*(max 1 m⁻¹)^2*‖F‖^2)
  let c (k : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm F) k
  have hBd : ∀ᶠ ε in cutoffFilter,
      ‖∫ p, (g ε : ℂ)⁻¹ * ⟪U ε,V ε 0 p (U ε)⟫_ℂ ∂μ ε‖ ≤ K*R ε := by
    filter_upwards [hGap,hZero,hAI,self_mem_nhdsWithin,coupling_eventually_pos_real_cutoff hstrength]
      with ε hGap' hZero' hAI' hε hg
    let T := terminalLowModes (pow_pos (hr ε) 2)
    let X (k l : Grid 4) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) :=
      (g ε : ℂ)⁻¹*torusOperatorKernelCoeff (V ε 0 p) k l
    have hV (k l : Grid 4) := physicalEffectivePotential_fixedMode_mean_of_tuned_zero φ W hm (hr ε) hδ (ht ε)
      hB hε strength (counterterm ε) (logCutoff ε) (q ε) k l hGap' hZero' hAI'
    have hI (k l : Grid 4) : Integrable (X k l) (μ ε) := (hV k l).1.const_mul _
    have hOff (k l : Grid 4) (hkl : l ≠ k) : (∫ p, X k l p ∂μ ε) = 0 := by
      have h := physicalEffectivePotential_offDiagonal_mean_zero φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
        hB hε strength (counterterm ε) (logCutoff ε) (q ε) k l hkl
      have hRaw : (∫ p, torusOperatorKernelCoeff (V ε 0 p) k l ∂μ ε) = 0 := by
        simpa only [torusOperatorFourierBasis_apply] using h
      simp only [X,integral_const_mul,hRaw,mul_zero]
    have hEq : (∫ p, (g ε : ℂ)⁻¹ * ⟪U ε,V ε 0 p (U ε)⟫_ℂ ∂μ ε) =
        ∑ k ∈ T, (conj (c k)*c k)*(∫ p, X k k p ∂μ ε) :=
      integral_terminal_low_source_eq_diagonal_sum (μ ε) hm (pow_pos (hr ε) 2) (V ε 0)
        (g ε) F hI hOff
    have hR : 0 ≤ R ε := div_nonneg (integral_nonneg fun _ ↦ by positivity) hg.le
    have hExp (k : Grid 4) (hk : k ∈ T) :
        Real.exp (2*(α*(r ε)^2)*squareSum (periodicFrequency 1 k)) ≤ Real.exp (2*α) := by
      have h := (mem_terminalLowModes (pow_pos (hr ε) 2) k).1 hk
      apply Real.exp_le_exp.mpr
      calc
        _ = (2*α)*((r ε)^2*squareSum (periodicFrequency 1 k)) := by ring
        _ ≤ (2*α)*1 := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := mul_one _
    have hQ (k : Grid 4) (hk : k ∈ T) :
        ‖conj (c k)*c k * (∫ p, X k k p ∂μ ε)‖ ≤
          (Real.exp (2*α)*R ε)*(‖c k‖^2*((torusOperatorModeLipschitzConstant k : ℝ)^2/2)) := by
      have hG : 0 < g ε := hg
      simp only [norm_mul,Complex.norm_conj,X,integral_const_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hG,pow_two]
      have hLocal := mul_le_mul_of_nonneg_left (hV k k).2 (inv_nonneg.mpr hg.le)
      have hMoment : 0 ≤ ∫ x, |A ε x| * ‖x‖^2 := integral_nonneg fun x ↦
        mul_nonneg (abs_nonneg (A ε x)) (sq_nonneg ‖x‖)
      have hLocal' := mul_le_mul_of_nonneg_left
        ((hLocal.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hExp k hk) (by positivity : 0 ≤
              (torusOperatorModeLipschitzConstant k : ℝ)^2/2)) hMoment) (inv_nonneg.mpr hg.le))))
        (mul_nonneg (norm_nonneg (c k)) (norm_nonneg (c k)))
      refine hLocal'.trans_eq ?_
      dsimp only [R]
      simp only [div_eq_mul_inv]
      ring
    rw [hEq]
    calc
      _ ≤ ∑ k ∈ T, ‖conj (c k)*c k * (∫ p, X k k p ∂μ ε)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ T, (Real.exp (2*α)*R ε)*(‖c k‖^2*((torusOperatorModeLipschitzConstant k : ℝ)^2/2)) :=
        Finset.sum_le_sum hQ
      _ ≤ K*R ε := by
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (sum_green_source_diagonalModeWeight_le hm F T)
          (mul_nonneg (Real.exp_nonneg _) hR)).trans_eq ?_
        dsimp only [K]
        ring
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hBd ?_
  simpa only [mul_zero] using hDecay.const_mul K

omit [IsProbabilityMeasure P] in
theorem tendsto_testedCharacteristic_of_dependent_centered_shift
    {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    {l : Filter ι} (μ : ∀ i, Measure (S i)) (Y : ∀ i, S i → ℝ)
    (b : ι → ℝ) (t : ℝ) (z : ℂ) (hB : Tendsto b l (𝓝 0))
    (hPhase : Tendsto (fun i ↦ testedCharacteristic (μ i) (fun p ↦ Y i p-b i) t) l (𝓝 z)) :
    Tendsto (fun i ↦ testedCharacteristic (μ i) (Y i) t) l (𝓝 z) := by
  have hC : Continuous (fun x : ℝ ↦ Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)) := by fun_prop
  have h := (hC.continuousAt.tendsto.comp hB).mul hPhase
  simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul] at h
  refine h.congr fun i ↦ ?_
  exact (testedCharacteristic_add_const (P := μ i) (fun p ↦ Y i p-b i) (b i) t).symm.trans
    (congrArg (fun Z ↦ testedCharacteristic (μ i) Z t) (funext fun p ↦ sub_add_cancel _ _))

end FixedMass
