import FixedMass.PhysicalTerminalNoiseMode

/-! The pure microscopic-noise entry of the terminal Fourier covariance. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalNoiseFourier_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem complex_product_re_im (z w : ℂ) :
    z*w = (((z.re*w.re : ℝ) : ℂ) - ((z.im*w.im : ℝ) : ℂ)) +
      (((z.re*w.im : ℝ) : ℂ) + ((z.im*w.re : ℝ) : ℂ))*Complex.I := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private theorem integral_complex_product_re_im
    (μ : Measure Ω) (z w : Ω → ℂ)
    (hrr : Integrable (fun p ↦ (z p).re*(w p).re) μ)
    (hii : Integrable (fun p ↦ (z p).im*(w p).im) μ)
    (hri : Integrable (fun p ↦ (z p).re*(w p).im) μ)
    (hir : Integrable (fun p ↦ (z p).im*(w p).re) μ) :
    (∫ p, z p*w p ∂μ) =
      (((∫ p, (z p).re*(w p).re ∂μ : ℝ) : ℂ) - ((∫ p, (z p).im*(w p).im ∂μ : ℝ) : ℂ)) +
      (((∫ p, (z p).re*(w p).im ∂μ : ℝ) : ℂ) + ((∫ p, (z p).im*(w p).re ∂μ : ℝ) : ℂ))*Complex.I := by
  have h : (fun p ↦ z p*w p) = (fun p ↦
      (((z p).re*(w p).re : ℝ) : ℂ) - (((z p).im*(w p).im : ℝ) : ℂ) +
        ((((z p).re*(w p).im : ℝ) : ℂ) + (((z p).im*(w p).re : ℝ) : ℂ))*Complex.I) :=
    funext fun p ↦ complex_product_re_im (z p) (w p)
  rw [h]
  let A (p : Ω) : ℂ := ((z p).re*(w p).re : ℝ)
  let B (p : Ω) : ℂ := ((z p).im*(w p).im : ℝ)
  let C (p : Ω) : ℂ := ((z p).re*(w p).im : ℝ)
  let D (p : Ω) : ℂ := ((z p).im*(w p).re : ℝ)
  have hA : Integrable A μ := hrr.ofReal
  have hB : Integrable B μ := hii.ofReal
  have hC : Integrable C μ := hri.ofReal
  have hD : Integrable D μ := hir.ofReal
  change (∫ p, (A-B) p + (C+D) p * Complex.I ∂μ) = _
  rw [integral_add (hA.sub hB) ((hC.add hD).mul_const _)]
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [integral_sub hA hB,integral_mul_const,integral_add hC hD]
  simp only [A,B,C,D,integral_complex_ofReal]

set_option maxHeartbeats 1400000 in
theorem tendsto_physical_terminal_pure_noise_FourierCovariance
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength : ℝ} (hstrength : 0 < strength) (k l : Fin 2 → Grid 4) :
    Tendsto (fun ε ↦ uvOrderedCumulant P (fun i ω ↦
      (coupling strength ε : ℂ)⁻¹ *
        torusOperatorKernelCoeff (torusMultiplication ((coupling strength ε : ℂ) • φ.sample W ε ω))
          (k i) (l i))) cutoffFilter (𝓝 (if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0)) := by
  let f (i : Fin 2) (b : Bool) := unitTorusMicroscopicModeTest (k i) (l i) b
  let F (i : Fin 2) := torusOperatorModeFn 1 (l i-k i)
  let X (ε : ℝ) (i : Fin 2) (b : Bool) (p : Ω) := ∫ x, f i b x * (φ.sample W ε p x).re
  let Z (ε : ℝ) (i : Fin 2) (p : Ω) := (coupling strength ε : ℂ)⁻¹ *
    torusOperatorKernelCoeff (torusMultiplication ((coupling strength ε : ℂ) • φ.sample W ε p))
      (k i) (l i)
  have hLim (a b : Bool) : Tendsto (fun ε ↦ ((∫ p, X ε 0 a p * X ε 1 b p ∂P : ℝ) : ℂ))
      cutoffFilter (𝓝 ((∫ x, f 0 a x*f 1 b x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_integral_mollified_actual_noise_product φ W _ _
        (lipschitzWith_unitTorusMicroscopicModeTest (k 0) (l 0) a)
        (lipschitzWith_unitTorusMicroscopicModeTest (k 1) (l 1) b))
  have h := ((hLim false false).sub (hLim true true)).add (((hLim false true).add (hLim true false)).mul_const Complex.I)
  have hF (a b : Bool) : Integrable (fun x ↦ f 0 a x*f 1 b x) (volume : Measure UnitTorus) :=
    ((f 0 a).continuous.mul (f 1 b).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hD : (∫ x, F 0 x*F 1 x) = if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0 := by
    simp only [F,← torusOperatorModeFn_unit_frequency_add,integral_torusOperatorModeFn_unit,
      show (l 0-k 0)+(l 1-k 1) = l 0+l 1-(k 0+k 1) by abel,sub_eq_zero]
  have hTarget := (integral_complex_product_re_im (volume : Measure UnitTorus) (F 0) (F 1)
    (hF false false) (hF true true) (hF false true) (hF true false)).symm.trans hD
  change (((∫ x, f 0 false x*f 1 false x : ℝ) : ℂ) - ((∫ x, f 0 true x*f 1 true x : ℝ) : ℂ)) +
    (((∫ x, f 0 false x*f 1 true x : ℝ) : ℂ) + ((∫ x, f 0 true x*f 1 false x : ℝ) : ℂ))*Complex.I =
    _ at hTarget
  rw [hTarget] at h
  refine h.congr' ?_
  filter_upwards [coupling_eventually_pos_real_cutoff hstrength,self_mem_nhdsWithin] with ε hg hε
  have hZI (i : Fin 2) (b : Bool) : MemLp (X ε i b) 2 P := by
    let a := ∫ x, f i b x • φ.test hε x
    exact (whiteNoise_terminal_memLp_two W a).ae_eq
      (ae_integral_mollified_actual_noise_test W φ hε (f i b)).symm
  have hZero (i : Fin 2) (b : Bool) : (∫ p, X ε i b p ∂P) = 0 := by
    rw [integral_congr_ae (ae_integral_mollified_actual_noise_test W φ hε (f i b))]
    exact whiteNoise_terminalMean_eq_zero W _
  have hRe (i : Fin 2) (p : Ω) : (Z ε i p).re = X ε i false p :=
    normalized_microscopicModeComponent_eq_integral φ W ε hg.ne' (k i) (l i) false p
  have hIm (i : Fin 2) (p : Ω) : (Z ε i p).im = X ε i true p :=
    normalized_microscopicModeComponent_eq_integral φ W ε hg.ne' (k i) (l i) true p
  have hI (a b : Bool) : Integrable (fun p ↦ X ε 0 a p * X ε 1 b p) P :=
    (hZI 0 a).integrable_mul (hZI 1 b)
  have hμ (i : Fin 2) : (∫ p, Z ε i p ∂P) = 0 := by
    have hEq : Z ε i = (fun p ↦ ((X ε i false p : ℝ) : ℂ) + ((X ε i true p : ℝ) : ℂ)*Complex.I) :=
      funext fun p ↦ by
        rw [← hRe i p,← hIm i p,Complex.re_add_im]
    rw [hEq,integral_add ((hZI i false).integrable (by norm_num)).ofReal
      (((hZI i true).integrable (by norm_num)).ofReal.mul_const _),integral_mul_const]
    simp only [integral_complex_ofReal,hZero,Complex.ofReal_zero,zero_mul,add_zero]
  change _ = uvOrderedCumulant P (Z ε)
  rw [uvOrderedCumulant_two,hμ,hμ,zero_mul,sub_zero]
  have hPair := integral_complex_product_re_im P (Z ε 0) (Z ε 1)
    (by simpa only [hRe] using hI false false)
    (by simpa only [hIm] using hI true true)
    (by simpa only [hRe,hIm] using hI false true)
    (by simpa only [hRe,hIm] using hI true false)
  simpa only [hRe,hIm] using hPair.symm

end FixedMass
