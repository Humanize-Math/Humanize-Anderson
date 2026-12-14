import PAM4D.TorusDysonRandomH7
import PAM4D.TorusCompactSpectralProbe
import PAM4D.TorusFourierBasis

/-! Literal operator action and its angular Fourier coefficients. -/

open Filter Function MeasureTheory Finset
open scoped BigOperators ENNReal InnerProductSpace ContinuousMap

noncomputable section
namespace PAM4D

private theorem integrable_angularPhase_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {J : ℝ → E} (hJ : Integrable J) (σ : ℝ) :
    Integrable (fun t => Complex.exp ((-(σ*t):ℝ)*Complex.I) • J t) := by
  have hP : Continuous (fun t : ℝ => Complex.exp ((-(σ*t):ℝ)*Complex.I)) := by fun_prop
  refine hJ.norm.mono' (hP.aestronglyMeasurable.smul hJ.aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem angularKernelFourier_mapCLM {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℂ] F) {J : ℝ → E} (hJ : Integrable J) (σ : ℝ) :
    angularKernelFourier (fun t => A (J t)) σ = A (angularKernelFourier J σ) := by
  unfold angularKernelFourier
  change (∫ t, Complex.exp ((-(σ*t):ℝ)*Complex.I) • A (J t)) =
    A (∫ t, Complex.exp ((-(σ*t):ℝ)*Complex.I) • J t)
  rw [← A.integral_comp_comm (integrable_angularPhase_smul hJ σ)]
  simp only [map_smul]

variable {L : ℝ} [Fact (0 < L)]

theorem torusOperatorKernelCoeff_apply_tsum (J : PhysicalTorusOperator L) (f : PhysicalTorusL2 L) (k : Grid 4) :
    (∑' l, (torusOperatorFourierBasis L).repr f l * torusOperatorKernelCoeff J k l) =
      ⟪torusOperatorMode L k,J f⟫_ℂ := by
  let e := torusOperatorFourierBasis L
  let F := (innerSL ℂ (torusOperatorMode L k)).comp J
  have h := ((e.hasSum_repr f).mapL F).tsum_eq
  simpa only [e,F,map_smul,ContinuousLinearMap.comp_apply,torusOperatorFourierBasis_apply,
    smul_eq_mul,torusOperatorKernelCoeff] using h

theorem torusOperatorKernelCoeff_apply_finset (J : PhysicalTorusOperator L)
    (s : Finset (Grid 4)) (c : Grid 4 → ℂ) (k : Grid 4) :
    (∑ l ∈ s, c l * torusOperatorKernelCoeff J k l) =
      ⟪torusOperatorMode L k,J (∑ l ∈ s, c l • torusOperatorMode L l)⟫_ℂ := by
  let F := (innerSL ℂ (torusOperatorMode L k)).comp J
  change _ = F (∑ l ∈ s, c l • torusOperatorMode L l)
  simp only [map_sum,map_smul,smul_eq_mul,F,ContinuousLinearMap.comp_apply,torusOperatorKernelCoeff]
  rfl

theorem torusAngularOperator_apply (J : ℝ → PhysicalTorusOperator L) (hJ : Integrable J)
    (f : PhysicalTorusL2 L) (σ : ℝ) :
    (angularKernelFourier J σ) f = angularKernelFourier (fun t => J t f) σ :=
  (angularKernelFourier_mapCLM (ContinuousLinearMap.apply ℂ (PhysicalTorusL2 L) f) hJ σ).symm

theorem torusTimeH7Coord_angularOperatorCoeff (hL : 1 ≤ L)
    {J : ℝ → PhysicalTorusOperator L} (hJ : Integrable J) (z : TorusResidualFrequency) :
    torusTimeH7Coord L (fun t => torusOperatorKernelH5 hL (J t)) z =
      (torusCompactOperatorWeight L z : ℂ)*torusOperatorKernelCoeff (angularKernelFourier J z.1) z.2.1 z.2.2 := by
  obtain ⟨C,_,hC⟩ := torusOperatorKernelH5_norm_le
  let E := (torusOperatorKernelH5Linear hL).mkContinuous (C*L^2) (hC L hL)
  have hMap := angularKernelFourier_mapCLM E hJ z.1
  unfold torusTimeH7Coord torusCompactOperatorWeight
  change (Real.sqrt (torusResidualH7toH5Weight L z):ℂ)*angularKernelFourier (fun t => E (J t)) z.1 z.2 = _
  rw [hMap]
  change (Real.sqrt (torusResidualH7toH5Weight L z):ℂ)*torusOperatorKernelH5 hL (angularKernelFourier J z.1) z.2 = _
  rw [torusOperatorKernelH5_apply]
  unfold torusOperatorH5Coord
  push_cast
  ring

def compactTorusDysonTimeOperator (U : C(PAMTorus L,ℂ)) (χ : ℝ → ℂ) (t : ℝ) : PhysicalTorusOperator L :=
  χ t • compactTorusContinuousDyson U t

theorem compactTorusDysonTimeOperator_integrable (U : C(PAMTorus L,ℂ)) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hχS : HasCompactSupport χ) : Integrable (compactTorusDysonTimeOperator U χ) := by
  obtain ⟨R,hR,hSupp⟩ := hχS.exists_pos_le_norm
  let D := Real.exp (‖U‖*R)
  have hM : StronglyMeasurable (compactTorusDysonTimeOperator U χ) :=
    hχ.stronglyMeasurable.smul (compactTorusDysonOperatorPositive_stronglyMeasurable U.continuous.measurable
      (norm_nonneg U) (fun x => U.norm_coe_le_norm x))
  refine ((hχ.integrable_of_hasCompactSupport hχS).norm.mul_const D).mono' hM.aestronglyMeasurable
    (.of_forall fun t => ?_)
  by_cases ht : R ≤ ‖t‖
  · simp [compactTorusDysonTimeOperator,hSupp t ht]
  have hD : ‖compactTorusContinuousDyson U t‖ ≤ D := by
    unfold compactTorusContinuousDyson compactTorusDysonOperatorPositive
    split_ifs with ht₀
    · refine (compactTorusDysonOperator_norm_le U.continuous.measurable (norm_nonneg U)
          (fun x => U.norm_coe_le_norm x) ht₀).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left ((le_abs_self t).trans
          (le_of_lt (by simpa only [Real.norm_eq_abs] using lt_of_not_ge ht))) (norm_nonneg _)
    · simpa only [norm_zero] using Real.exp_nonneg (‖U‖*R)
  change ‖χ t • compactTorusContinuousDyson U t‖ ≤ ‖χ t‖*D
  exact (norm_smul_le (χ t) (compactTorusContinuousDyson U t)).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg _))

theorem compactTorusDysonH7Element_angularOperator_coe (hL : 1 ≤ L) (U : C(PAMTorus L,ℂ)) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hχS : HasCompactSupport χ) :
    (compactTorusDysonH7Element hL U hχ hχS : TorusResidualFrequency → ℂ) =ᵐ[torusResidualFrequencyMeasure]
      fun z => (torusCompactOperatorWeight L z:ℂ)*
        torusOperatorKernelCoeff (angularKernelFourier (compactTorusDysonTimeOperator U χ) z.1) z.2.1 z.2.2 := by
  have h := (torusTimeH7Coord_memLp L (compactTorusDysonTimeH5_stronglyMeasurable hL U hχ)
    (compactTorusDysonTimeH5_integrable hL U hχ hχS)).coeFn_toLp
  have hOp (t : ℝ) : compactTorusDysonTimeH5 hL U χ t =
      torusOperatorKernelH5 hL (compactTorusDysonTimeOperator U χ t) := by
    change χ t • torusOperatorKernelH5Linear hL (compactTorusContinuousDyson U t) =
      torusOperatorKernelH5Linear hL (χ t • compactTorusContinuousDyson U t)
    rw [map_smul]
  refine h.mono fun z hz => ?_
  change compactTorusDysonH7Element hL U hχ hχS z = _
  rw [show compactTorusDysonH7Element hL U hχ hχS z = torusTimeH7Coord L (compactTorusDysonTimeH5 hL U χ) z from hz,
    funext hOp,torusTimeH7Coord_angularOperatorCoeff hL (compactTorusDysonTimeOperator_integrable U hχ hχS)]

end PAM4D
