import FixedMass.PhysicalTerminalOriginalNoiseOffset
import FixedMass.PhysicalTerminalFourierDiagonal

/-! Literal fixed Fourier modes of the microscopic multiplication
operator are scalar tests of the same original white noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalNoiseMode_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def unitTorusMicroscopicModeTest (k l : Grid 4) (isImag : Bool) : C(UnitTorus, ℝ) :=
  ⟨fun x ↦ modeComponentValue isImag (torusOperatorModeFn 1 (l-k) x), by
    cases isImag
    · exact Complex.continuous_re.comp (continuous_unitTorusOperatorModeFn _)
    · exact Complex.continuous_im.comp (continuous_unitTorusOperatorModeFn _)⟩

theorem lipschitzWith_unitTorusMicroscopicModeTest (k l : Grid 4) (isImag : Bool) :
    LipschitzWith (torusOperatorModeLipschitzConstant (l-k)) (unitTorusMicroscopicModeTest k l isImag) := by
  have h := lipschitzWith_torusOperatorModeFn (l-k)
  cases isImag
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    exact ((Complex.abs_re_le_norm (torusOperatorModeFn 1 (l-k) x - torusOperatorModeFn 1 (l-k) y)).trans
      (by simpa only [dist_eq_norm] using h.dist_le_mul x y))
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    exact ((Complex.abs_im_le_norm (torusOperatorModeFn 1 (l-k) x - torusOperatorModeFn 1 (l-k) y)).trans
      (by simpa only [dist_eq_norm] using h.dist_le_mul x y))

theorem torusOperatorKernelCoeff_microscopicNoise_eq_test
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε : ℝ) (g : ℝ) (k l : Grid 4) (ω : Ω) :
    torusOperatorKernelCoeff (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) k l =
      (g : ℂ) * ∫ x, torusOperatorModeFn 1 (l-k) x * ((φ.sample W ε ω x).re : ℂ) := by
  let e (i : Grid 4) := torusOperatorMode 1 i
  let u := φ.sample W ε ω
  let a := (g : ℂ) • u
  change ⟪e k, torusMultiplication a (e l)⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := 1) k,torusOperatorMode_coe (L := 1) l,
    torusMultiplication_coe a (e l)] with x hk hl hx
  change e k x = torusOperatorModeFn 1 k x at hk
  change e l x = torusOperatorModeFn 1 l x at hl
  rw [RCLike.inner_apply,hx,hk,hl,← torusOperatorModeFn_unit_neg,
    sub_eq_add_neg,torusOperatorModeFn_unit_frequency_add]
  have hReal : (u x : ℂ) = ((u x).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [u,φ.sample_real]
  rw [show a x = (g : ℂ) * u x from rfl, hReal, Complex.ofReal_re]
  ring

theorem normalized_microscopicModeComponent_eq_integral
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε : ℝ) {g : ℝ} (hg : g ≠ 0) (k l : Grid 4) (isImag : Bool) (ω : Ω) :
    modeComponentValue isImag ((g : ℂ)⁻¹ *
      torusOperatorKernelCoeff (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) k l) =
      ∫ x, unitTorusMicroscopicModeTest k l isImag x * (φ.sample W ε ω x).re := by
  rw [torusOperatorKernelCoeff_microscopicNoise_eq_test, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hg : (g : ℂ) ≠ 0), one_mul]
  have hI : Integrable (fun x ↦ torusOperatorModeFn 1 (l-k) x * ((φ.sample W ε ω x).re : ℂ)) volume :=
    ((continuous_unitTorusOperatorModeFn _).mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (φ.sample W ε ω).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  cases isImag
  · simp only [modeComponentValue,Bool.false_eq_true,if_false]
    refine (integral_re hI).symm.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      simp [unitTorusMicroscopicModeTest,modeComponentValue,Complex.mul_re]
  · simp only [modeComponentValue,if_true]
    refine (integral_im hI).symm.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      simp [unitTorusMicroscopicModeTest,modeComponentValue,Complex.mul_im]

theorem integral_sq_normalized_microscopicModeComponent_sub_original_le
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) {g : ℝ} (hg : g ≠ 0) (k l : Grid 4) (isImag : Bool) :
    let f := unitTorusMicroscopicModeTest k l isImag
    (∫ ω, (modeComponentValue isImag ((g : ℂ)⁻¹ *
      torusOperatorKernelCoeff (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) k l) -
        W.evaluate (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f) ω)^2 ∂P) ≤
      ((torusOperatorModeLipschitzConstant (l-k) : ℝ) * (ε*φ.radius))^2 := by
  intro f
  simp_rw [normalized_microscopicModeComponent_eq_integral φ W ε hg k l isImag]
  exact integral_sq_mollified_actual_noise_sub_whiteNoise_le W φ hε f
    (lipschitzWith_unitTorusMicroscopicModeTest k l isImag)

theorem tendsto_integral_mollified_actual_noise_product
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (f g : C(UnitTorus, ℝ)) {A B : ℝ≥0} (hf : LipschitzWith A f) (hg : LipschitzWith B g) :
    Tendsto (fun ε ↦ ∫ ω, (∫ x, f x * (φ.sample W ε ω x).re) *
      (∫ x, g x * (φ.sample W ε ω x).re) ∂P) cutoffFilter (𝓝 (∫ x, f x*g x)) := by
  let ν : Measure UnitTorus := volume
  let F := ContinuousMap.toLp 2 ν ℝ f
  let G := ContinuousMap.toLp 2 ν ℝ g
  let fε (ε : ℝ) : RealTorusL2 :=
    if hε : 0 < ε then ∫ x, f x • φ.test hε x else F
  let gε (ε : ℝ) : RealTorusL2 :=
    if hε : 0 < ε then ∫ x, g x • φ.test hε x else G
  have hε : Tendsto (fun x : ℝ ↦ x) cutoffFilter (𝓝 0) := nhdsWithin_le_nhds
  have hF : Tendsto fε cutoffFilter (𝓝 F) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    have h := (hε.mul_const φ.radius).const_mul (A : ℝ)
    simp only [zero_mul,mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hPos : 0 < ε := hε
    simpa only [fε,dif_pos hPos] using φ.norm_integral_smul_test_sub_le hPos f hf
  have hG : Tendsto gε cutoffFilter (𝓝 G) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    have h := (hε.mul_const φ.radius).const_mul (B : ℝ)
    simp only [zero_mul,mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hPos : 0 < ε := hε
    simpa only [gε,dif_pos hPos] using φ.norm_integral_smul_test_sub_le hPos g hg
  have hLimit : ⟪F,G⟫_ℝ = ∫ x, f x*g x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν f,
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν g] with x hx hy
    change F x = f x at hx
    change G x = g x at hy
    rw [hx,hy,RCLike.inner_apply,RCLike.conj_to_real,mul_comm]
  have h : Tendsto (fun ε ↦ ⟪fε ε,gε ε⟫_ℝ) cutoffFilter (𝓝 ⟪F,G⟫_ℝ) := hF.inner hG
  rw [hLimit] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hPos : 0 < ε := hε
  change ⟪fε ε,gε ε⟫_ℝ = _
  simp only [fε,gε,dif_pos hPos]
  rw [← W.integral_noise_product]
  apply integral_congr_ae
  filter_upwards [ae_integral_mollified_actual_noise_test W φ hPos f,
    ae_integral_mollified_actual_noise_test W φ hPos g] with ω h₁ h₂
  exact congrArg₂ (· * ·) h₁.symm h₂.symm

theorem tendsto_physical_terminal_pure_noise_modeComponentCovariance
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength : ℝ} (hstrength : 0 < strength) (k l : Fin 2 → Grid 4) (isImag : Fin 2 → Bool) :
    Tendsto (fun ε ↦ uvOrderedCumulant P (fun i ω ↦
      (modeComponentValue (isImag i) ((coupling strength ε : ℂ)⁻¹ *
        torusOperatorKernelCoeff (torusMultiplication ((coupling strength ε : ℂ) • φ.sample W ε ω))
          (k i) (l i)) : ℂ))) cutoffFilter
      (𝓝 ((∫ x, unitTorusMicroscopicModeTest (k 0) (l 0) (isImag 0) x *
        unitTorusMicroscopicModeTest (k 1) (l 1) (isImag 1) x : ℝ) : ℂ)) := by
  let f (i : Fin 2) := unitTorusMicroscopicModeTest (k i) (l i) (isImag i)
  let X (ε : ℝ) (i : Fin 2) (ω : Ω) := ∫ x, f i x * (φ.sample W ε ω x).re
  have h := tendsto_integral_mollified_actual_noise_product φ W (f 0) (f 1)
    (lipschitzWith_unitTorusMicroscopicModeTest (k 0) (l 0) (isImag 0))
    (lipschitzWith_unitTorusMicroscopicModeTest (k 1) (l 1) (isImag 1))
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  refine hC.congr' ?_
  filter_upwards [coupling_eventually_pos_real_cutoff hstrength,self_mem_nhdsWithin] with ε hg hε
  have hZero (i : Fin 2) : (∫ ω, X ε i ω ∂P) = 0 := by
    rw [integral_congr_ae (ae_integral_mollified_actual_noise_test W φ hε (f i))]
    exact whiteNoise_terminalMean_eq_zero W _
  simp_rw [normalized_microscopicModeComponent_eq_integral φ W ε hg.ne']
  rw [uvOrderedCumulant_two]
  change ((∫ ω, X ε 0 ω * X ε 1 ω ∂P : ℝ) : ℂ) =
    (∫ ω, (X ε 0 ω : ℂ) * (X ε 1 ω : ℂ) ∂P) -
      (∫ ω, (X ε 0 ω : ℂ) ∂P) * (∫ ω, (X ε 1 ω : ℂ) ∂P)
  simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,hZero,Complex.ofReal_zero,mul_zero,sub_zero]

end FixedMass
