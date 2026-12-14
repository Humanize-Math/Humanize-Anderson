import FixedMass.PhysicalFixedMassIndependentCopy
import FixedMass.PhysicalFixedMassNativeObservable

/-! The native limit on the independent-copy probability space and its
tensor evaluations in terms of the two coordinate samples. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ComplexConjugate FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance independentObservable_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance independentObservable_nativeMeasurable : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance independentObservable_nativeBorel : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

def fixedMassCanonicalObservedNative {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ) (ε : ℝ) (ω : Ω) :
    UnitTorusNativeStrongJointDistribution :=
  unitTorusJointNativeStrongDistribution (unitTorusObservedDistribution W m strength ε hm
    (fun p ↦ fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε p)) ω)

theorem measurable_fixedMassCanonicalObservedNative {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ) (ε : ℝ) :
    Measurable (fixedMassCanonicalObservedNative φ W hm strength C ε) :=
  continuous_unitTorusJointNativeStrongDistribution.measurable.comp
    (measurable_unitTorusObservedDistribution W m strength ε hm
      ((measurable_fixedMassInverseVersion m hm strength ε (C ε)).comp (φ.measurable_sample W ε)))

theorem fixedMassCanonicalObservedNativeLaw_eq_map {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ) (ε : ℝ) :
    fixedMassCanonicalObservedNativeLaw P φ W hm strength C ε =
      P.map (measurable_fixedMassCanonicalObservedNative φ W hm strength C ε).aemeasurable := rfl

theorem ae_fixedMassCanonicalObservedNative_tensor {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m strength ε : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (hε : ε ∈ Ioo (0:ℝ) 1)
    (C : ℝ → ℝ) (F K : UnitTorusNativeTestSpace) :
    (fun ω ↦ (fixedMassCanonicalObservedNative φ W hm strength C ε ω).2
        (unitTorusNativeKernelTensor F K)) =ᵐ[(P : Measure Ω)]
      (fun ω ↦ normalizedMatrix m strength ε hm
        (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω))
        (torusInitialDataL2 F.value) (torusInitialDataL2 K.value)) := by
  filter_upwards [ae_fixedMassCanonical_inverse φ W hm hStrength C hε] with ω hInv
  let R := fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)
  have hReal (x : UnitTorus) : conj (φ.sample W ε ω x) = φ.sample W ε ω x := by
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im,φ.sample_real W ε ω x,neg_zero]
  have hSymm (f k : UnitTorusL2) : ⟪R f,k⟫_ℂ = ⟪f,R k⟫_ℂ :=
    domainInverse_inner_symmetric hInv (fixedMassOperator_inner_symmetric m strength ε (C ε)
      (φ.sample W ε ω) hReal) f k
  have hNorm (f k : UnitTorusL2) :
      ⟪normalizedKernel m strength ε hm R f,k⟫_ℂ = ⟪f,normalizedKernel m strength ε hm R k⟫_ℂ := by
    simp only [normalizedKernel,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,Complex.conj_ofReal,
      hSymm f k,bareGreen_inner_symmetric m hm f k]
  exact unitTorusNativeStrongKernel_tensor_of_symmetric_operator
    (normalizedKernel m strength ε hm R) hNorm F K

def fixedMassCanonicalIndependentLimitNative {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (p : Ω × Ω) :
    UnitTorusNativeStrongJointDistribution :=
  unitTorusJointNativeStrongDistribution
    (unitTorusLimitDistribution (fixedMassProductFirstWhiteNoise P W)
      (fixedMassProductIndependentWhiteNoise P W) (beta strength) m hm p)

theorem measurable_fixedMassCanonicalIndependentLimitNative {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) :
    Measurable (fixedMassCanonicalIndependentLimitNative P W hm strength) :=
  continuous_unitTorusJointNativeStrongDistribution.measurable.comp
    (measurable_unitTorusLimitDistribution (fixedMassProductFirstWhiteNoise P W)
      (fixedMassProductIndependentWhiteNoise P W) (beta strength) m hm)

theorem fixedMassCanonicalIndependentLimitNativeLaw_eq_map {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) :
    fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength =
      (fixedMassIndependentCopyProbability P).map
        (measurable_fixedMassCanonicalIndependentLimitNative P W hm strength).aemeasurable := rfl

theorem ae_fixedMassCanonicalIndependentLimitNative_tensor {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m strength : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (F K : UnitTorusNativeTestSpace) :
    let b := beta strength
    let q := unitTorusNativeGreenProduct m F K
    (fun p ↦ (fixedMassCanonicalIndependentLimitNative P W hm strength p).2
        (unitTorusNativeKernelTensor F K)) =ᵐ[(P : Measure Ω).prod (P : Measure Ω)]
      (fun p ↦ b⁻¹^2*(b*W.evaluate q p.1+Real.sqrt (1-b^2)*W.evaluate q p.2)) :=
  ae_unitTorusNativeStrongGaussianKernel_tensor
    (fixedMassProductFirstWhiteNoise P W) (fixedMassProductIndependentWhiteNoise P W)
    (beta_properties hStrength hCrit).1.ne' hm F K

end FixedMass
