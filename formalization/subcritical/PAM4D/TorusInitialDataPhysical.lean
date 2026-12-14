import PAM4D.TorusInitialDataContraction
import PAM4D.TorusInitialDataOperator

/-! Identification of the fixed-period Sobolev contraction with the kernel applied to initial data. -/

open Filter Function MeasureTheory Finset
open scoped BigOperators ENNReal InnerProductSpace ContinuousMap

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "count₄" => (Measure.count : Measure (Grid 4))

def torusInitialDataSpectralTest (f : PhysicalTorusL2 L) (im : Bool) (l : Grid 4) : ℝ :=
  torusInitialDataTestWeight L l * torusInitialDataComponent im ((torusOperatorFourierBasis L).repr f l)

def torusInitialDataPhysicalProbe (f : PhysicalTorusL2 L)
    (hf : ∀ im, MemLp (torusInitialDataSpectralTest f im) 2 count₄) : Bool → TorusInitialDataTestPart :=
  fun im => (hf im).toLp (torusInitialDataSpectralTest f im)

theorem torusInitialDataPhysicalProbe_coe (f : PhysicalTorusL2 L)
    (hf : ∀ im, MemLp (torusInitialDataSpectralTest f im) 2 count₄) (im : Bool) (l : Grid 4) :
    torusInitialDataPhysicalProbe f hf im l = torusInitialDataSpectralTest f im l :=
  Measure.ae_count_iff.mp (hf im).coeFn_toLp l

private theorem torusInitialDataProduct_integral_parts (c U : Grid 4 → ℂ)
    (hI : ∀ i j, Integrable (fun l => torusInitialDataComponent i (c l)*torusInitialDataComponent j (U l)) count₄) :
    Integrable (fun l => c l*U l) count₄ ∧
    (∫ l, c l*U l ∂count₄).re = (∫ l, (c l).re*(U l).re ∂count₄) - (∫ l, (c l).im*(U l).im ∂count₄) ∧
    (∫ l, c l*U l ∂count₄).im = (∫ l, (c l).re*(U l).im ∂count₄) + (∫ l, (c l).im*(U l).re ∂count₄) := by
  let R (l : Grid 4) := (c l).re*(U l).re - (c l).im*(U l).im
  let I (l : Grid 4) := (c l).re*(U l).im + (c l).im*(U l).re
  have hR : Integrable R count₄ := (hI false false).sub (hI true true)
  have hIm : Integrable I count₄ := (hI false true).add (hI true false)
  have hU : Integrable (fun l => c l*U l) count₄ := by
    refine ((Complex.ofRealCLM.integrable_comp hR).add ((Complex.ofRealCLM.integrable_comp hIm).mul_const Complex.I)).congr ?_
    exact .of_forall fun l => Complex.re_add_im (c l*U l)
  refine ⟨hU,?_,?_⟩
  · change Complex.reCLM (∫ l, c l*U l ∂count₄) = _
    rw [← Complex.reCLM.integral_comp_comm hU]
    exact integral_sub (hI false false) (hI true true)
  · change Complex.imCLM (∫ l, c l*U l ∂count₄) = _
    rw [← Complex.imCLM.integral_comp_comm hU]
    exact integral_add (hI false true) (hI true false)

set_option maxHeartbeats 1300000 in
theorem torusInitialDataMap_angularOperator_coe (u : CompactTimeH7) (J : ℝ → PhysicalTorusOperator L)
    (hJ : Integrable J)
    (hu : ⇑u =ᵐ[torusResidualFrequencyMeasure] fun z => (torusCompactOperatorWeight L z:ℂ)*
      torusOperatorKernelCoeff (angularKernelFourier J z.1) z.2.1 z.2.2)
    (f : PhysicalTorusL2 L) (hf : ∀ im, MemLp (torusInitialDataSpectralTest f im) 2 count₄) (im : Bool) :
    ⇑(torusInitialDataMap L (torusInitialDataPhysicalProbe f hf) u im) =ᵐ[torusInitialDataFrequencyMeasure] fun z =>
      torusInitialDataOutWeight L z * torusInitialDataComponent im
        ⟪torusOperatorMode L z.2,angularKernelFourier (fun t => J t f) z.1⟫_ℂ := by
  let c (l : Grid 4) := (torusOperatorFourierBasis L).repr f l
  let U (z : TorusResidualFrequency) := torusOperatorKernelCoeff (angularKernelFourier J z.1) z.2.1 z.2.2
  let q := torusInitialDataPhysicalProbe f hf
  let Q (i : Bool) (l : Grid 4) := torusInitialDataComponent i (c l)
  have hq (i : Bool) (l : Grid 4) : q i l = torusInitialDataTestWeight L l * Q i l :=
    torusInitialDataPhysicalProbe_coe f hf i l
  have hP (i j : Bool) := torusInitialDataRealMap_weighted L (q i) u j U (Q i) hu (hq i)
  have hI : ∀ᵐ z ∂torusInitialDataFrequencyMeasure, ∀ i j,
      Integrable (fun l => Q i l*torusInitialDataComponent j (U (z.1,(z.2,l)))) count₄ := by
    filter_upwards [torusInitialDataRealMap_raw_integrable L (q false) u false U (Q false) hu (hq false),
      torusInitialDataRealMap_raw_integrable L (q false) u true U (Q false) hu (hq false),
      torusInitialDataRealMap_raw_integrable L (q true) u false U (Q true) hu (hq true),
      torusInitialDataRealMap_raw_integrable L (q true) u true U (Q true) hu (hq true)] with z h₀ h₁ h₂ h₃
    intro i j
    cases i <;> cases j <;> assumption
  have hEval (z : TorusInitialDataFrequency)
      (hz : Integrable (fun l => c l*U (z.1,(z.2,l))) count₄) :
      (∫ l, c l*U (z.1,(z.2,l)) ∂count₄) =
        ⟪torusOperatorMode L z.2,angularKernelFourier (fun t => J t f) z.1⟫_ℂ := by
    rw [integral_countable' hz]
    simp only [count_real_singleton,one_smul]
    rw [← torusAngularOperator_apply J hJ]
    exact torusOperatorKernelCoeff_apply_tsum (angularKernelFourier J z.1) f z.2
  cases im
  · let V := torusInitialDataRealMap L (q false) false u
    let W := torusInitialDataRealMap L (q true) true u
    filter_upwards [Lp.coeFn_sub V W,hP false false,hP true true,hI] with z h₀ h₁ h₂ hz
    obtain ⟨hi,hre,_⟩ := torusInitialDataProduct_integral_parts c (fun l => U (z.1,(z.2,l))) hz
    have h := hEval z hi
    change (V-W) z = torusInitialDataOutWeight L z * (⟪torusOperatorMode L z.2,
      angularKernelFourier (fun t => J t f) z.1⟫_ℂ).re
    rw [h₀,Pi.sub_apply,h₁,h₂,← mul_sub,← h,hre]
    rfl
  · let V := torusInitialDataRealMap L (q false) true u
    let W := torusInitialDataRealMap L (q true) false u
    filter_upwards [Lp.coeFn_add V W,hP false true,hP true false,hI] with z h₀ h₁ h₂ hz
    obtain ⟨hi,_,him⟩ := torusInitialDataProduct_integral_parts c (fun l => U (z.1,(z.2,l))) hz
    have h := hEval z hi
    change (V+W) z = torusInitialDataOutWeight L z * (⟪torusOperatorMode L z.2,
      angularKernelFourier (fun t => J t f) z.1⟫_ℂ).im
    rw [h₀,Pi.add_apply,h₁,h₂,← mul_add,← h,him]
    rfl

/-- The fixed physical Dyson kernel gives the literal evolution of the initial datum. -/
theorem compactTorusDyson_initialData_coe (hL : 1 ≤ L) (A : C(PAMTorus L,ℂ)) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hχS : HasCompactSupport χ)
    (f : PhysicalTorusL2 L) (hf : ∀ im, MemLp (torusInitialDataSpectralTest f im) 2 count₄) (im : Bool) :
    ⇑(torusInitialDataMap L (torusInitialDataPhysicalProbe f hf) (compactTorusDysonH7Element hL A hχ hχS) im)
        =ᵐ[torusInitialDataFrequencyMeasure] fun z =>
      torusInitialDataOutWeight L z * torusInitialDataComponent im
        ⟪torusOperatorMode L z.2,angularKernelFourier (fun t => χ t • (compactTorusContinuousDyson A t) f) z.1⟫_ℂ :=
  torusInitialDataMap_angularOperator_coe _ _ (compactTorusDysonTimeOperator_integrable A hχ hχS)
    (compactTorusDysonH7Element_angularOperator_coe hL A hχ hχS) f hf im

end PAM4D
