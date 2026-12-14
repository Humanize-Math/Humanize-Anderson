import FixedMass.DistributionSynthesis
import FixedMass.QuadraticTightnessSynthesis

/-! The physical probes in the Baire argument are actual smooth, real,
periodic tests, obtained by synthesis of their rapid Fourier coefficients. -/

open Filter Function MeasureTheory PAM4D
open scoped ContDiff ENNReal

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def asUnitTorusRapidTest (f : UnitTorusRapidCoefficientSpace) :
    FourierDistribution.RapidTest unitTorusModeWeight :=
  ⟨f.1 0, fun n ↦ (rapidCoefficient_norm_hasSum f n).summable.congr fun i ↦ by
    rw [f.2 n i, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight i)) _)]⟩

/-- Real native periodic function associated with a rapid test, embedded
into the complex-valued continuous functions used by the resolvent. -/
def unitTorusNativeRapidTest (f : UnitTorusRapidCoefficientSpace) : C(UnitTorus, ℂ) :=
  ⟨fun x ↦ (unitNativeFourierSynthesis (asUnitTorusRapidTest f) x : ℂ),
    Complex.continuous_ofReal.comp (unitNativeFourierSynthesis (asUnitTorusRapidTest f)).continuous⟩

theorem unitTorusNativeRapidTest_real (f : UnitTorusRapidCoefficientSpace) (x : UnitTorus) :
    (unitTorusNativeRapidTest f x).im = 0 :=
  Complex.ofReal_im _

theorem unitTorusNativeRapidTest_smooth (f : UnitTorusRapidCoefficientSpace) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ unitTorusNativeRapidTest f (torusProjection4 1 x)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_unitNativeFourierSynthesis (asUnitTorusRapidTest f))

theorem unitTorusNativeRapidTest_toL2 (f : UnitTorusRapidCoefficientSpace) :
    torusInitialDataL2 (unitTorusNativeRapidTest f) = unitTorusRapidCoefficientL2 f := by
  let a (i : RealTorusMode) := f.1 0 i
  let u := unitTorusNativeRapidTest f
  have ha : Summable (fun i ↦ |a i|) := by
    simpa only [a, Real.norm_eq_abs] using (rapidCoefficient_norm_hasSum f 0).summable
  have hC : Summable (fun i ↦ a i • continuousRealMode i) := by
    refine Summable.of_norm_bounded _ ha fun i ↦ ?_
    refine (norm_smul_le (a i) (continuousRealMode i)).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ((ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ ?_)
    change ‖(realTorusModeFn i x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_realTorusModeFn i x
  have hu : u = ∑' i, a i • continuousRealMode i := by
    ext1 x
    have hPoint : Summable (fun i ↦ a i * realTorusModeFn i x) := by
      refine Summable.of_norm_bounded _ ha fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_realTorusModeFn i x)
    have hR := Complex.ofRealCLM.hasSum hPoint.hasSum
    have hS := (ContinuousMap.evalCLM ℝ x).hasSum hC.hasSum
    refine HasSum.unique (hR.congr_fun fun i ↦ ?_) hS
    change a i • (realTorusModeFn i x : ℂ) = ((a i * realTorusModeFn i x : ℝ) : ℂ)
    rw [Complex.real_smul, Complex.ofReal_mul]
  have hEq : torusInitialDataL2 u = continuousModesToL2 u := by
    apply Lp.ext
    have hL : (torusInitialDataL2 u) =ᵐ[(volume : Measure UnitTorus)] u :=
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) u
    have hR : (continuousModesToL2 u) =ᵐ[(volume : Measure UnitTorus)] u :=
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) u
    exact hL.trans hR.symm
  change torusInitialDataL2 u = _
  rw [hEq, hu]
  have hS := continuousModesToL2.hasSum hC.hasSum
  refine (HasSum.unique (hS.congr_fun fun i ↦ ?_) (hasSum_unitTorusRapidCoefficientL2 f))
  change a i • complexRealTorusMode i = continuousModesToL2 (a i • continuousRealMode i)
  rw [map_smul]
  congr 1

private theorem continuousRealMode_smooth (i : RealTorusMode) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ continuousRealMode i (torusProjection4 1 x)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_realTorusModeFn_lift i)

private theorem continuousRealMode_toL2 (i : RealTorusMode) :
    torusInitialDataL2 (continuousRealMode i) = complexRealTorusMode i := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (continuousRealMode i)).trans (complexRealTorusMode_coe i).symm

/-- Every single or polarized kernel coordinate in the separating family
has a native smooth real representative. -/
theorem unitTorusPhysicalProbe_native_test (m : ℝ) (hm : 0 < m) (j : ℕ) :
    ∃ F : C(UnitTorus, ℂ),
      ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)) ∧
      (∀ x, (F x).im = 0) ∧ torusInitialDataL2 F = (unitTorusPhysicalProbe m hm j).test := by
  unfold unitTorusPhysicalProbe
  rcases unitTorusProbeEnumeration j with i | p
  · refine ⟨0, ?_, ?_, ?_⟩
    · exact contDiff_const
    · simp
    · simp only [torusInitialDataL2, map_zero, noiseModeProbe]
  · rcases p with ⟨i, k⟩
    refine ⟨continuousRealMode i + continuousRealMode k,
      (continuousRealMode_smooth i).add (continuousRealMode_smooth k), ?_, ?_⟩
    · intro x
      change ((realTorusModeFn i x : ℂ) + (realTorusModeFn k x : ℂ)).im = 0
      simp
    · change ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℂ
        (continuousRealMode i + continuousRealMode k) = complexRealTorusMode i + complexRealTorusMode k
      rw [map_add]
      exact congrArg₂ (· + ·) (continuousRealMode_toL2 i) (continuousRealMode_toL2 k)

/-- The first coordinate of each separating probe is a literal smooth
periodic real test of the original noise. -/
theorem unitTorusPhysicalProbe_native_noiseTest (m : ℝ) (hm : 0 < m) (j : ℕ) :
    ∃ F : C(UnitTorus, ℝ),
      ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)) ∧
      ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ F =
        (unitTorusPhysicalProbe m hm j).noiseTest := by
  unfold unitTorusPhysicalProbe
  rcases unitTorusProbeEnumeration j with i | p
  · let F : C(UnitTorus, ℝ) := ⟨realTorusModeFn i, continuous_realTorusModeFn i⟩
    refine ⟨F, contDiff_realTorusModeFn_lift i, ?_⟩
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) F).trans
      (realTorusMode_coe i).symm
  · refine ⟨0, contDiff_const, ?_⟩
    exact map_zero _

end
end FixedMass
