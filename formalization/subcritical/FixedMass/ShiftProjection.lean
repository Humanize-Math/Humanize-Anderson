import FixedMass.ShiftKernelLaw

open MeasureTheory ProbabilityTheory PAM4D Filter Set
open scoped FixedMass Topology InnerProductSpace

noncomputable section
namespace FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

def shiftProjection (F K : UnitTorusNativeTestSpace)
    (x : UnitTorusNativeStrongJointDistribution) : ℝ × ℝ :=
  (shiftZ x, x.2 (unitTorusNativeKernelTensor F K))

theorem continuous_shiftProjection (F K : UnitTorusNativeTestSpace) :
    Continuous (shiftProjection F K) :=
  continuous_shiftZ.prodMk ((continuous_eval_const (unitTorusNativeKernelTensor F K)).comp continuous_snd)

def projectedLaw (F K : UnitTorusNativeTestSpace)
    (q : ProbabilityMeasure UnitTorusNativeStrongJointDistribution) : ProbabilityMeasure (ℝ × ℝ) :=
  q.map (continuous_shiftProjection F K).measurable.aemeasurable

variable {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {m : ℝ} (hm : 0 < m) {strength : ℝ} (C : ℝ → ℝ)
  (F K : UnitTorusNativeTestSpace)

theorem shiftProjection_observed (hs : 0 < strength) :
    ∀ᶠ ε in cutoffFilter, MeasurePreserving
      (fun ω => (W.evaluate (torusConstantNoiseTest 1) ω,
        inverseProbe φ W hm strength (torusInitialDataL2 F.value) (torusInitialDataL2 K.value)
          ε (C ε) ω)) (P : Measure Ω)
      (projectedLaw F K (fixedMassCanonicalObservedNativeLaw P φ W hm strength C ε) : Measure _) := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  constructor
  · exact (W.measurable_evaluate _).prodMk
      ((continuous_normalizedMatrix _ _ _ _ _ _).measurable.comp
        ((measurable_fixedMassInverseVersion _ _ _ _ _).comp (φ.measurable_sample W ε)))
  · unfold projectedLaw
    rw [ProbabilityMeasure.toMeasure_map, fixedMassCanonicalObservedNativeLaw_eq_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map (continuous_shiftProjection F K).measurable
        (measurable_fixedMassCanonicalObservedNative φ W hm strength C ε)]
    apply Measure.map_congr
    filter_upwards [shiftZ_observed P φ W hm strength C ε,
      ae_fixedMassCanonicalObservedNative_tensor φ W hm hs hε C F K] with ω hz ht
    exact Prod.ext hz.symm ht.symm

theorem shiftProjection_limit (strength : ℝ) :
    ((P : Measure Ω).prod P).map (fun p =>
      (W.evaluate (torusConstantNoiseTest 1) p.1,
       W.evaluate ((beta strength)⁻¹ • unitTorusNativeGreenProduct m F K) p.1 +
       W.evaluate (independentCoefficient (beta strength) • unitTorusNativeGreenProduct m F K) p.2)) =
      (projectedLaw F K (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength) : Measure _) := by
  unfold projectedLaw
  rw [ProbabilityMeasure.toMeasure_map, fixedMassCanonicalIndependentLimitNativeLaw_eq_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map (continuous_shiftProjection F K).measurable
      (measurable_fixedMassCanonicalIndependentLimitNative P W hm strength)]
  apply Measure.map_congr
  have ht := ae_unitTorusNativeStrongGaussianKernel_tensor_probe (fixedMassProductFirstWhiteNoise P W)
    (fixedMassProductIndependentWhiteNoise P W) (beta strength) m hm F K
  filter_upwards [shiftZ_limit P W hm strength, ht] with p hz hp
  simp only [gaussianProbe, zero_add] at hp
  exact Prod.ext hz.symm hp.symm

theorem tendsto_shiftProjection
    (h : Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm strength C) cutoffFilter
      (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength))) :
    Tendsto (fun ε => projectedLaw F K (fixedMassCanonicalObservedNativeLaw P φ W hm strength C ε))
      cutoffFilter (𝓝 (projectedLaw F K (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_shiftProjection F K)

theorem green_native_real :
    ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm (torusInitialDataL2 F.value) x).im = 0 := by
  rw [← unitTorusRapidCoefficientL2_unitNativeFourierAnalysis]
  obtain ⟨f, hf, he⟩ := bareGreen_rapidCoefficientL2_exists_continuous_real m hm (unitNativeFourierAnalysis F)
  filter_upwards [he] with x hx
  rw [hx, hf]

/-- For each pair of smooth real tests, the unshifted joint law gives
convergence in law of the scalar kernel pairing after the counterterm shift. -/
theorem tendsto_shifted_native_probe (hs : 0 < strength)
    (h : Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm strength C) cutoffFilter
      (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)))
    {a : ℝ → ℝ} {d : ℝ} (ha : Tendsto a cutoffFilter (𝓝 d)) (b : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun ε => ∫ ω, b (inverseProbe φ W hm strength (torusInitialDataL2 F.value)
      (torusInitialDataL2 K.value) ε (shiftedCounterterm strength C a ε) ω) ∂(P : Measure Ω))
      cutoffFilter (𝓝 (∫ x, b (x.2 - d * shiftCoefficient m strength hm
        (torusInitialDataL2 F.value) (torusInitialDataL2 K.value))
        ∂(projectedLaw F K (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength) :
          Measure (ℝ × ℝ)))) := by
  have hg := (Lp.memLp (unitTorusNativeGreenProduct m F K)).ae_eq
    (ae_unitTorusNativeGreenProduct m hm F K)
  have he : unitTorusNativeGreenProduct m F K = greenProductTest m hm
      (torusInitialDataL2 F.value) (torusInitialDataL2 K.value) hg :=
    Lp.ext ((ae_unitTorusNativeGreenProduct m hm F K).trans (greenProductTest_coe m hm _ _ hg).symm)
  have hq := shiftProjection_limit P φ W hm F K strength
  rw [he] at hq
  exact tendsto_counterterm_shift φ W hm strength _ _ (green_native_real hm F) (green_native_real hm K)
    hg C a ha (shiftProjection_observed P φ W hm C F K hs) hq (tendsto_shiftProjection P φ W hm C F K h) b

end FixedMass
