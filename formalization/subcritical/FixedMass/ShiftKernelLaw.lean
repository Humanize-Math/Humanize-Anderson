import FixedMass.ShiftKernel
import FixedMass.PhysicalFixedMassNativeNoiseTest

open MeasureTheory ProbabilityTheory PAM4D Filter CountertermShift Set
open scoped FixedMass Topology InnerProductSpace

noncomputable section
namespace FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace ShiftKernel := borel _
local instance : BorelSpace ShiftKernel := ⟨rfl⟩
local instance : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

def shiftOne : UnitTorusNativeTestSpace :=
  NativePeriodicTest.mk (ContinuousMap.const UnitTorus (1 : ℂ)) (fun _ => rfl) contDiff_const

theorem shiftOne_eq : unitTorusNativeNoiseTest shiftOne = torusConstantNoiseTest 1 := by
  apply Lp.ext
  filter_upwards [ae_unitTorusNativeNoiseTest shiftOne, torusConstantNoiseTest_coe (L := 1)] with x hx hy
  rw [hx, hy, inv_one, one_pow]
  rfl

def shiftZ (p : UnitTorusNativeStrongJointDistribution) : ℝ := p.1 shiftOne

theorem continuous_shiftZ : Continuous shiftZ :=
  (continuous_eval_const shiftOne).comp continuous_fst

def shiftCorrection (m strength d : ℝ) (hm : 0 < m) : ShiftKernel :=
  (d * (beta strength)⁻¹) • shiftKernel (bareGreen m hm * bareGreen m hm)

def kernelMarginal (q : ProbabilityMeasure UnitTorusNativeStrongJointDistribution) :
    ProbabilityMeasure ShiftKernel :=
  q.map continuous_snd.measurable.aemeasurable

def translatedKernelLaw (q : ProbabilityMeasure UnitTorusNativeStrongJointDistribution)
    (A : ShiftKernel) : ProbabilityMeasure ShiftKernel :=
  q.map (continuous_snd.sub (continuous_const (y := A))).measurable.aemeasurable

variable {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {m : ℝ} (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ)

theorem shiftZ_observed (ε : ℝ) :
    (shiftZ ∘ fixedMassCanonicalObservedNative φ W hm strength C ε) =ᵐ[(P : Measure Ω)]
      W.evaluate (torusConstantNoiseTest 1) := by
  rw [← shiftOne_eq]
  exact ae_fixedMassCanonicalObservedNative_noise φ W hm strength C ε shiftOne

theorem shiftZ_limit :
    (shiftZ ∘ fixedMassCanonicalIndependentLimitNative P W hm strength) =ᵐ[(P : Measure Ω).prod P]
      (fun p => W.evaluate (torusConstantNoiseTest 1) p.1) := by
  rw [← shiftOne_eq]
  exact ae_fixedMassCanonicalIndependentLimitNative_noise P W hm strength shiftOne

theorem shiftZ_observed_law (ε : ℝ) :
    (fixedMassCanonicalObservedNativeLaw P φ W hm strength C ε : Measure _).map shiftZ =
      gaussianReal 0 1 := by
  rw [fixedMassCanonicalObservedNativeLaw_eq_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map continuous_shiftZ.measurable
      (measurable_fixedMassCanonicalObservedNative φ W hm strength C ε),
    Measure.map_congr (shiftZ_observed P φ W hm strength C ε)]
  exact constant_standard_normal W

theorem shiftZ_limit_law :
    (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength : Measure _).map shiftZ =
      gaussianReal 0 1 := by
  rw [fixedMassCanonicalIndependentLimitNativeLaw_eq_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map continuous_shiftZ.measurable
      (measurable_fixedMassCanonicalIndependentLimitNative P W hm strength)]
  exact (Measure.map_congr (shiftZ_limit P W hm strength)).trans
    (constant_standard_normal (fixedMassProductFirstWhiteNoise P W))

/-- Add the prescribed multiple of the coupling to the counterterm. -/
def shiftedCounterterm (strength : ℝ) (C a : ℝ → ℝ) (ε : ℝ) :=
  C ε + coupling strength ε * a ε

def kernelTest (F : BoundedContinuousFunction ShiftKernel ℝ) :
    BoundedContinuousFunction UnitTorusNativeStrongJointDistribution ℝ :=
  F.compContinuous ⟨Prod.snd, continuous_snd⟩

theorem integral_kernel_observed (a : ℝ → ℝ) (F : BoundedContinuousFunction ShiftKernel ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, kernelTest F x * weight (a ε) (shiftZ x)
        ∂(fixedMassCanonicalObservedNativeLaw P φ W hm strength C ε : Measure _)) =
      ∫ x, F x ∂(kernelMarginal (fixedMassCanonicalObservedNativeLaw P φ W hm strength
        (shiftedCounterterm strength C a) ε) : Measure _) := by
  let T (R : UnitTorusOperator) := F (shiftKernel (normalizedKernel m strength ε hm R))
  have hT : Measurable T := F.continuous.measurable.comp
    (measurable_shiftKernel.comp (continuous_normalizedKernel _ _ _ _).measurable)
  have he := integral_inverseVersion_shift_counterterm φ W hm hε strength (C ε) (a ε)
    hT ⟨‖F‖, fun _ => F.norm_coe_le_norm _⟩
  unfold kernelMarginal
  rw [ProbabilityMeasure.toMeasure_map, integral_map continuous_snd.measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  simp only [fixedMassCanonicalObservedNativeLaw_eq_map, ProbabilityMeasure.toMeasure_map]
  rw [integral_map (measurable_fixedMassCanonicalObservedNative φ W hm strength C ε).aemeasurable
      (show Continuous (fun x => kernelTest F x * weight (a ε) (shiftZ x)) from
        (kernelTest F).continuous.mul ((continuous_weight (a ε)).comp continuous_shiftZ)).aestronglyMeasurable,
    integral_map (measurable_fixedMassCanonicalObservedNative φ W hm strength
      (shiftedCounterterm strength C a) ε).aemeasurable
      (show Continuous (fun x : UnitTorusNativeStrongJointDistribution => F x.2) from
        F.continuous.comp continuous_snd).aestronglyMeasurable]
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [shiftZ_observed P φ W hm strength C ε] with ω hω
  simp only [Function.comp_apply] at hω
  rw [hω]
  rfl

theorem integral_kernel_limit (d : ℝ) (F : BoundedContinuousFunction ShiftKernel ℝ) :
    (∫ x, kernelTest F x * weight d (shiftZ x)
        ∂(fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength : Measure _)) =
      ∫ x, F x ∂(translatedKernelLaw (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)
        (shiftCorrection m strength d hm) : Measure _) := by
  let A := shiftCorrection m strength d hm
  have hc : Continuous (fun x : UnitTorusNativeStrongJointDistribution => x.2 - A) :=
    continuous_snd.sub continuous_const
  have hB : AEMeasurable (fixedMassCanonicalIndependentLimitNative P W hm strength)
      (fixedMassIndependentCopyProbability P : Measure _) := (measurable_fixedMassCanonicalIndependentLimitNative P W hm strength).aemeasurable
  unfold translatedKernelLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map hc.measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  simp only [fixedMassCanonicalIndependentLimitNativeLaw_eq_map, ProbabilityMeasure.toMeasure_map]
  rw [integral_map hB
      (show Continuous (fun x => kernelTest F x * weight d (shiftZ x)) from
        (kernelTest F).continuous.mul ((continuous_weight d).comp continuous_shiftZ)).aestronglyMeasurable,
    integral_map hB (show Continuous (fun x : UnitTorusNativeStrongJointDistribution => F (x.2 - A)) from
      F.continuous.comp hc).aestronglyMeasurable]
  refine Eq.trans ?_ (translate_limit_kernel W (fixedMassProductFirstWhiteNoise P W)
    (fixedMassProductIndependentWhiteNoise P W) (fun _ _ => rfl) (fun _ _ => rfl)
    m (beta strength) d hm F)
  apply integral_congr_ae
  filter_upwards [shiftZ_limit P W hm strength] with p hp
  simp only [Function.comp_apply] at hp
  rw [hp]
  rfl

/-- Weak convergence on the strong dual of the smooth kernel tests. -/
theorem tendsto_shifted_kernel
    (h : Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm strength C) cutoffFilter
      (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)))
    {a : ℝ → ℝ} {d : ℝ} (ha : Tendsto a cutoffFilter (𝓝 d)) :
    Tendsto (fun ε => kernelMarginal (fixedMassCanonicalObservedNativeLaw P φ W hm strength
      (shiftedCounterterm strength C a) ε)) cutoffFilter
      (𝓝 (translatedKernelLaw (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm strength)
        (shiftCorrection m strength d hm))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have ht := tendsto_weighted_integral h continuous_shiftZ
    (Eventually.of_forall (shiftZ_observed_law P φ W hm strength C))
    (shiftZ_limit_law P φ W hm strength) ha (kernelTest F)
  rw [integral_kernel_limit P φ W hm strength d F] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  exact integral_kernel_observed P φ W hm strength C a F hε

end FixedMass
