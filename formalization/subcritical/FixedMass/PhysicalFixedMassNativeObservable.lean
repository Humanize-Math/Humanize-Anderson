import FixedMass.QuadraticTightnessGaussian
import FixedMass.DistributionNativeTopology
import FixedMass.CanonicalLimit
import FixedMass.MarkedKernelForm
import FixedMass.MassShift

/-! Evaluation of the limiting kernel on the native smooth tensors appearing
in the fixed-mass theorem. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalFixedMassNativeObservable_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The native smooth tensor test on the whole product torus. -/
def unitTorusNativeKernelTensor (F K : UnitTorusNativeTestSpace) : UnitTorusNativeKernelTestSpace :=
  NativePeriodicTest.mk (unitNativeTensor F.value K.value) (fun x ↦ by
    change (F.value x.1 * K.value x.2).im = 0
    rw [Complex.mul_im, F.im_zero, K.im_zero, mul_zero, zero_mul, add_zero])
    (contDiff_unitNativeTensor F.value K.value F.smooth K.smooth)

theorem unitTorusRapidCoefficientL2_unitNativeFourierAnalysis (F : UnitTorusNativeTestSpace) :
    unitTorusRapidCoefficientL2 (unitNativeFourierAnalysis F) = torusInitialDataL2 F.value := by
  have hA := hasSum_unitTorusRapidCoefficientL2 (unitNativeFourierAnalysis F)
  have hF := hasSum_unitNativeRealFourier F.value F.smooth F.im_zero
  apply HasSum.unique hA
  simpa only [unitNativeFourierAnalysis_coeff, RCLike.real_smul_eq_coe_smul (K := ℂ)] using hF

/-- Haar L² representative of the product of the two bare Green images. -/
def unitTorusNativeGreenProduct (m : ℝ) (F K : UnitTorusNativeTestSpace) : RealTorusL2 :=
  unitTorusRapidGreenProduct m (unitNativeFourierAnalysis F) (unitNativeFourierAnalysis K)

theorem ae_unitTorusNativeGreenProduct (m : ℝ) (hm : 0 < m) (F K : UnitTorusNativeTestSpace) :
    ⇑(unitTorusNativeGreenProduct m F K) =ᵐ[(volume : Measure UnitTorus)]
      (fun x ↦ (bareGreen m hm (torusInitialDataL2 F.value) x).re *
        (bareGreen m hm (torusInitialDataL2 K.value) x).re) := by
  simpa only [unitTorusNativeGreenProduct, unitTorusRapidCoefficientL2_unitNativeFourierAnalysis] using
    ae_unitTorusRapidGreenProduct m hm (unitNativeFourierAnalysis F) (unitNativeFourierAnalysis K)

theorem unitTorusNativeStrongKernel_tensor (d : UnitTorusKernelDistribution)
    (F K : UnitTorusNativeTestSpace) :
    unitTorusNativeStrongKernel d (unitTorusNativeKernelTensor F K) =
      d.pair (unitNativeTensorTest F.value K.value F.smooth K.smooth) := by
  rw [unitTorusNativeStrongKernel_apply]
  exact congrArg d.pair (unitNativeProductTest_tensor F.value K.value F.smooth K.smooth F.im_zero K.im_zero)

theorem ae_unitTorusNativeStrongGaussianKernel_tensor_probe
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P) (b m : ℝ) (hm : 0 < m)
    (F K : UnitTorusNativeTestSpace) :
    (fun w ↦ unitTorusNativeStrongKernel (unitTorusGaussianKernel W W' b m hm w).1
        (unitTorusNativeKernelTensor F K)) =ᵐ[P]
      gaussianProbe W W' b 0 (unitTorusNativeGreenProduct m F K) := by
  let t := unitNativeTensorTest F.value K.value F.smooth K.smooth
  have hQ : HasSum (fun p ↦ t.1 p • greenModeProduct m hm p.1 p.2)
      (unitTorusNativeGreenProduct m F K) := by
    refine (hasSum_unitTorusRapidGreenProduct m hm
      (unitNativeFourierAnalysis F) (unitNativeFourierAnalysis K)).congr_fun fun p ↦ ?_
    simp only [unitNativeFourierAnalysis_coeff]
    rfl
  simpa only [unitTorusNativeStrongKernel_tensor, t] using
    ae_unitTorusGaussianKernel_pair_of_hasSum W W' b m hm t (unitTorusNativeGreenProduct m F K) hQ

/-- The actual native strong-dual limit evaluated against a real smooth
tensor is the prescribed mixture of the original and independent white noises
evaluated on the product of the two Green images. -/
theorem ae_unitTorusNativeStrongGaussianKernel_tensor
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P) {b m : ℝ} (hb : b ≠ 0) (hm : 0 < m)
    (F K : UnitTorusNativeTestSpace) :
    let q := unitTorusNativeGreenProduct m F K
    (fun w ↦ unitTorusNativeStrongKernel (unitTorusGaussianKernel W W' b m hm w).1
        (unitTorusNativeKernelTensor F K)) =ᵐ[P]
      (fun w ↦ b⁻¹ ^ 2 * (b * W.evaluate q w + Real.sqrt (1 - b ^ 2) * W'.evaluate q w)) := by
  intro q
  refine (ae_unitTorusNativeStrongGaussianKernel_tensor_probe W W' b m hm F K).trans ?_
  have hZ := W.linearIsometry_coeFn (0 : RealTorusL2)
  rw [map_zero] at hZ
  have h0 : W.evaluate 0 =ᵐ[P] fun _ ↦ 0 := hZ.symm.trans (Lp.coeFn_zero ℝ 2 P)
  filter_upwards [gaussianProbe_eq_mixture W W' hb 0 q, h0] with w hw hz
  rw [hw, hz, zero_add]

theorem unitTorusNativeStrongKernel_tensor_of_symmetric_operator (A : UnitTorusOperator)
    (hA : ∀ f k : UnitTorusL2, ⟪A f, k⟫_ℂ = ⟪f, A k⟫_ℂ)
    (F K : UnitTorusNativeTestSpace) :
    unitTorusNativeStrongKernel (unitTorusOperatorDistribution A).1
      (unitTorusNativeKernelTensor F K) =
        (⟪torusInitialDataL2 F.value, A (torusInitialDataL2 K.value)⟫_ℂ).re := by
  rw [unitTorusNativeStrongKernel_tensor,
    unitTorusOperatorDistribution_pair_nativeTensor A F.value K.value F.smooth K.smooth F.im_zero K.im_zero]
  let f := torusInitialDataL2 F.value
  let k := torusInitialDataL2 K.value
  have h : (⟪k, A f⟫_ℂ).re = (⟪f, A k⟫_ℂ).re := by
    rw [← hA k f]
    simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) f (A k))
  change ((⟪f, A k⟫_ℂ).re + (⟪k, A f⟫_ℂ).re) / 2 = (⟪f, A k⟫_ℂ).re
  rw [h]
  ring

/-- For each physical cutoff the native observation on a smooth tensor is
the normalized matrix element of the ordinary inverse on the original space. -/
theorem ae_unitTorusNativeStrongCanonicalObserved_tensor
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f k, IndepFun (W.evaluate f) (W'.evaluate k) (P : Measure Ω))
    {m strength ε : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (C : ℝ → ℝ) (F K : UnitTorusNativeTestSpace) :
    let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
    (fun w ↦ (unitTorusJointNativeStrongDistribution (M.observed C ε w)).2
        (unitTorusNativeKernelTensor F K)) =ᵐ[(P : Measure Ω)]
      (fun w ↦ normalizedMatrix m strength ε hm (M.realInverse C ε w)
        (torusInitialDataL2 F.value) (torusInitialDataL2 K.value)) := by
  intro M
  filter_upwards [canonicalLawData_inverse hm φ W W' hind hStrength C hε] with w hInv
  let R := M.realInverse C ε w
  have hReal (x : UnitTorus) : conj (M.mollifiedNoise ε w x) = M.mollifiedNoise ε w x := by
    change conj (φ.sample W ε w x) = φ.sample W ε w x
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im, φ.sample_real W ε w x, neg_zero]
  have hSymm (f k : UnitTorusL2) : ⟪R f, k⟫_ℂ = ⟪f, R k⟫_ℂ := domainInverse_inner_symmetric hInv
    (fixedMassOperator_inner_symmetric m strength ε (C ε) (M.mollifiedNoise ε w) hReal)
    f k
  have hNorm (f k : UnitTorusL2) :
      ⟪normalizedKernel m strength ε hm R f, k⟫_ℂ =
        ⟪f, normalizedKernel m strength ε hm R k⟫_ℂ := by
    simp only [normalizedKernel, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, Complex.conj_ofReal,
      hSymm f k, bareGreen_inner_symmetric m hm f k]
  exact unitTorusNativeStrongKernel_tensor_of_symmetric_operator
    (normalizedKernel m strength ε hm R) hNorm F K

/-- The literal limiting member of the canonical joint law has the prescribed
white-noise mixture on each native smooth tensor. -/
theorem ae_unitTorusNativeStrongCanonicalLimit_tensor
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f k, IndepFun (W.evaluate f) (W'.evaluate k) (P : Measure Ω))
    {m strength : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (F K : UnitTorusNativeTestSpace) :
    let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
    let b := beta strength
    let q := unitTorusNativeGreenProduct m F K
    (fun w ↦ (unitTorusJointNativeStrongDistribution (M.limit w)).2
        (unitTorusNativeKernelTensor F K)) =ᵐ[(P : Measure Ω)]
      (fun w ↦ b⁻¹ ^ 2 * (b * W.evaluate q w + Real.sqrt (1 - b ^ 2) * W'.evaluate q w)) :=
  ae_unitTorusNativeStrongGaussianKernel_tensor W W'
    (beta_properties hStrength hCrit).1.ne' hm F K

end
end FixedMass
