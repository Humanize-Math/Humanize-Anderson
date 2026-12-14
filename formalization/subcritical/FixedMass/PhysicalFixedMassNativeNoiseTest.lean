import FixedMass.PhysicalFixedMassIndependentObservable

/-! Identification of the first component of each joint law on arbitrary
smooth real tests. The Fourier sums converge in the white-noise isometry
and almost surely as pairings of distributions. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance nativeNoiseTest_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Real Haar L² class of the native smooth test. -/
def unitTorusNativeNoiseTest (F : UnitTorusNativeTestSpace) : RealTorusL2 :=
  Complex.reCLM.compLpL 2 (volume : Measure UnitTorus) (torusInitialDataL2 F.value)

theorem ae_unitTorusNativeNoiseTest (F : UnitTorusNativeTestSpace) :
    ⇑(unitTorusNativeNoiseTest F) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ (F.value x).re := by
  filter_upwards [Complex.reCLM.coeFn_compLpL (torusInitialDataL2 F.value),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) F.value] with x hx hF
  exact hx.trans (congrArg Complex.re hF)

theorem hasSum_unitTorusNativeNoiseTest (F : UnitTorusNativeTestSpace) :
    HasSum (fun i ↦ (unitNativeTest F.value F.smooth).1 i • realTorusMode i)
      (unitTorusNativeNoiseTest F) := by
  let R := Complex.reCLM.compLpL 2 (volume : Measure UnitTorus)
  have hR (i : RealTorusMode) : R (complexRealTorusMode i) = realTorusMode i := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (complexRealTorusMode i),
      complexRealTorusMode_coe i, realTorusMode_coe i] with x hx hC hR
    exact hx.trans ((congrArg Complex.re hC).trans hR.symm)
  have h := hasSum_unitTorusRapidCoefficientL2 (unitNativeFourierAnalysis F)
  rw [unitTorusRapidCoefficientL2_unitNativeFourierAnalysis] at h
  refine (R.hasSum h).congr_fun fun i ↦ ?_
  rw [map_smul, hR, unitNativeFourierAnalysis_coeff]
  rfl

theorem ae_unitTorusNativeStrongDistribution_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (F : UnitTorusNativeTestSpace) :
    (fun ω ↦ unitTorusNativeStrongDistribution (unitTorusWhiteNoise W ω) F) =ᵐ[P]
      W.evaluate (unitTorusNativeNoiseTest F) := by
  let t := unitNativeTest F.value F.smooth
  let S (s : Finset RealTorusMode) := ∑ i ∈ s, t.1 i • realTorusMode i
  let X (s : Finset RealTorusMode) := W.linearIsometry (S s)
  have hS : Tendsto S atTop (𝓝 (unitTorusNativeNoiseTest F)) := hasSum_unitTorusNativeNoiseTest F
  have hX : Tendsto X atTop (𝓝 (W.linearIsometry (unitTorusNativeNoiseTest F))) :=
    (W.linearIsometry.continuous.tendsto _).comp hS
  have hTerm (s : Finset RealTorusMode) :
      ⇑(X s) =ᵐ[P] fun ω ↦ ∑ i ∈ s, t.1 i * W.evaluate (realTorusMode i) ω :=
    (W.linearIsometry_coeFn (S s)).trans (W.ae_evaluate_finset_smul s t.1 realTorusMode).symm
  have hAE : ∀ᵐ ω ∂P, Tendsto (fun s ↦ X s ω) atTop
      (𝓝 (unitTorusNativeStrongDistribution (unitTorusWhiteNoise W ω) F)) := by
    filter_upwards [ae_all_iff.mpr hTerm, ae_coeff_unitTorusWhiteNoise W] with ω hω hcoeff
    rw [unitTorusNativeStrongDistribution_apply]
    have hPair : HasSum (fun i ↦ (unitTorusWhiteNoise W ω).coeff i * t.1 i)
        ((unitTorusWhiteNoise W ω).pair t) := ((unitTorusWhiteNoise W ω).pair_summable t).hasSum
    refine Tendsto.congr (f₁ := fun s : Finset RealTorusMode ↦
      ∑ i ∈ s, (unitTorusWhiteNoise W ω).coeff i * t.1 i) ?_ hPair
    intro s
    rw [hω s]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i, mul_comm]
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset RealTorusMode))
  have hM := tendstoInMeasure_of_tendsto_ae (fun n ↦ Lp.aestronglyMeasurable (X (s n)))
    (hAE.mono fun _ h ↦ h.comp hs)
  exact (tendstoInMeasure_ae_unique hM (tendstoInMeasure_of_tendsto_Lp (hX.comp hs))).trans
    (W.linearIsometry_coeFn (unitTorusNativeNoiseTest F))

theorem ae_fixedMassCanonicalObservedNative_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ) (ε : ℝ) (F : UnitTorusNativeTestSpace) :
    (fun ω ↦ (fixedMassCanonicalObservedNative φ W hm strength C ε ω).1 F) =ᵐ[(P : Measure Ω)]
      W.evaluate (unitTorusNativeNoiseTest F) :=
  ae_unitTorusNativeStrongDistribution_noise W F

theorem ae_fixedMassCanonicalIndependentLimitNative_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (F : UnitTorusNativeTestSpace) :
    (fun p ↦ (fixedMassCanonicalIndependentLimitNative P W hm strength p).1 F)
        =ᵐ[(P : Measure Ω).prod (P : Measure Ω)]
      (fun p ↦ W.evaluate (unitTorusNativeNoiseTest F) p.1) :=
  ae_unitTorusNativeStrongDistribution_noise (fixedMassProductFirstWhiteNoise P W) F

end FixedMass
