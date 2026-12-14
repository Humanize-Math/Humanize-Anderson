import PAM4D.BridgeFourierElement

/-! Weighted Fourier elements of measurable Euclidean and periodic Dyson kernels. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

set_option maxHeartbeats 800000

def bridgePhysicalCutoff (α p : ℝ) (χ : ℝ → ℝ) (K : BridgeTransferSpaceTime → ℂ)
    (z : BridgeTransferSpaceTime) : ℂ :=
  χ z.1 • ((wholeGaussianWeight α p z.2.1 * wholeGaussianWeight α p z.2.2) • K z)

def bridgeTorusCutoff {L : ℝ} (α p : ℝ) (χ : ℝ → ℝ) (U : PAMTorus L → ℂ) :
    BridgeTransferSpaceTime → ℂ :=
  bridgePhysicalCutoff α p χ (bridgeDysonKernelAbsolute (periodMeasure4 L)
    (periodicHeatTransition L) (U ∘ torusProjection4 L))

def bridgeWholeCutoff (α p : ℝ) (χ : ℝ → ℝ) (V : Space4 → ℂ) :
    BridgeTransferSpaceTime → ℂ :=
  bridgePhysicalCutoff α p χ (bridgeDysonKernelAbsolute volume euclideanHeatTransition V)

private theorem bridgePhysicalCutoff_family_measurable {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) {p : ℝ} (hp : 0 ≤ p) {χ : ℝ → ℝ} (hχ : Measurable χ)
    {K : Ω → BridgeTransferSpaceTime → ℂ} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun z : Ω × BridgeTransferSpaceTime => bridgePhysicalCutoff α p χ (K z.1) z.2) := by
  have hw := wholeGaussianWeight_measurable α hp
  exact (hχ.comp (measurable_fst.comp measurable_snd)).smul
    (((hw.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
      (hw.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).smul hK)

theorem bridgeWholeCutoff_family_measurable {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {V : Ω → Space4 → ℂ} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun z : Ω × BridgeTransferSpaceTime => bridgeWholeCutoff α p χ (V z.1) z.2) :=
  bridgePhysicalCutoff_family_measurable α hp hχ
    (K := fun ω => bridgeDysonKernelAbsolute volume euclideanHeatTransition (V ω))
    (bridgeDysonKernelAbsolute_family_measurable volume euclideanHeatTransition
      euclideanHeatTransition_joint_measurable V hV)

theorem bridgeTorusCutoff_family_measurable {Ω : Type*} [MeasurableSpace Ω] {L : ℝ} [hL : Fact (0 < L)]
    (α : ℝ) {p : ℝ} (hp : 0 ≤ p) {χ : ℝ → ℝ} (hχ : Measurable χ)
    {U : Ω → PAMTorus L → ℂ} (hU : Measurable (Function.uncurry U)) :
    Measurable (fun z : Ω × BridgeTransferSpaceTime => bridgeTorusCutoff α p χ (U z.1) z.2) := by
  letI := periodMeasure4_finite hL.out
  have hU' : Measurable (Function.uncurry (fun ω => U ω ∘ torusProjection4 L)) :=
    hU.comp (measurable_fst.prodMk ((torusProjection4_measurePreserving L).measurable.comp measurable_snd))
  exact bridgePhysicalCutoff_family_measurable α hp hχ
    (K := fun ω => bridgeDysonKernelAbsolute (periodMeasure4 L) (periodicHeatTransition L) (U ω ∘ torusProjection4 L))
    (bridgeDysonKernelAbsolute_family_measurable (periodMeasure4 L) (periodicHeatTransition L)
      (periodicHeatTransition_joint_measurable L) (fun ω => U ω ∘ torusProjection4 L) hU')

theorem bridgeWholeCutoff_measurable (α : ℝ) {p : ℝ} (hp : 0 ≤ p) {χ : ℝ → ℝ}
    (hχ : Measurable χ) {V : Space4 → ℂ} (hV : Measurable V) :
    Measurable (bridgeWholeCutoff α p χ V) := by
  letI : MeasurableSpace Unit := ⊤
  have hU : Measurable (Function.uncurry (fun _ : Unit => V)) := hV.comp measurable_snd
  have hm := bridgeWholeCutoff_family_measurable α hp hχ hU
  exact hm.comp ((measurable_const : Measurable (fun _ : BridgeTransferSpaceTime => ())).prodMk measurable_id)

theorem bridgeTorusCutoff_measurable {L : ℝ} [Fact (0 < L)] (α : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {U : PAMTorus L → ℂ} (hU : Measurable U) :
    Measurable (bridgeTorusCutoff α p χ U) := by
  letI : MeasurableSpace Unit := ⊤
  have hU' : Measurable (Function.uncurry (fun _ : Unit => U)) := hU.comp measurable_snd
  have hm := bridgeTorusCutoff_family_measurable α hp hχ hU'
  exact hm.comp ((measurable_const : Measurable (fun _ : BridgeTransferSpaceTime => ())).prodMk measurable_id)

theorem bridgeWholeCutoff_eq {α p a b : ℝ} {χ : ℝ → ℝ} {V : Space4 → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖) :
    bridgeWholeCutoff α p χ V =
      bridgePhysicalCutoff α p χ (bridgeDysonKernelPositive volume euclideanHeatTransition V) := by
  ext z : 1
  rw [bridgeWholeCutoff, bridgePhysicalCutoff, bridgePhysicalCutoff,
    bridgeDysonKernelAbsolute_eq volume euclideanHeatTransition V z
      (fun ht => euclidean_bridgeDysonTerm_linear_norm_summable V ha hb ht hV z.2.1 z.2.2)]

theorem bridgeTorusCutoff_eq {L α p a : ℝ} (hL : 0 < L) {χ : ℝ → ℝ} {U : PAMTorus L → ℂ}
    (ha : 0 ≤ a) (hU : ∀ z, ‖U z‖ ≤ a) :
    bridgeTorusCutoff α p χ U =
      bridgePhysicalCutoff α p χ (bridgeDysonKernelPositive (periodMeasure4 L)
        (periodicHeatTransition L) (U ∘ torusProjection4 L)) := by
  ext z : 1
  rw [bridgeTorusCutoff, bridgePhysicalCutoff, bridgePhysicalCutoff,
    bridgeDysonKernelAbsolute_eq (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) z
      (fun ht => periodic_bridgeDysonTerm_norm_summable hL _ ha (fun _ => hU _) ht z.2.1 z.2.2)]

theorem bridgeCutoffs_sub {L α p a b : ℝ} (hL : 0 < L) {χ : ℝ → ℝ} {U : PAMTorus L → ℂ} {V : Space4 → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : ∀ z, ‖U z‖ ≤ a) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖) :
    bridgeTorusCutoff α p χ U - bridgeWholeCutoff α p χ V = bridgeTransferWeightedCutoff α p χ U V := by
  rw [bridgeTorusCutoff_eq hL ha hU, bridgeWholeCutoff_eq ha hb hV]
  ext z : 1
  simp only [Pi.sub_apply, bridgePhysicalCutoff, bridgeTransferWeightedCutoff,
    bridgeTransferWeightedKernelPositive, smul_sub]

theorem bridgePhysicalCutoff_integrable {α p τ T C d : ℝ} (hα : 0 < α) (hp : 1 < p)
    (hd : 0 ≤ d) {χ : ℝ → ℝ} (hχ : Integrable χ)
    (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    {K : BridgeTransferSpaceTime → ℂ} (hF : Measurable (bridgePhysicalCutoff α p χ K))
    (hBound : ∀ t ∈ Icc τ T, ∀ x y, ‖K (t, x, y)‖ ≤
      C * Real.exp (d * ‖x‖) * Real.exp (d * ‖y‖)) :
    Integrable (bridgePhysicalCutoff α p χ K) := by
  let w (x : Space4) := wholeGaussianWeight α p x * Real.exp (d * ‖x‖)
  have hw₀ (x : Space4) : 0 ≤ w x := mul_nonneg (wholeGaussianWeight_nonneg _ _ _) (Real.exp_nonneg _)
  have hw : Integrable w := by
    obtain ⟨B, hB, hWI, _⟩ := bridgeTransferWeight_lintegral_tail hα hp hd
    refine ⟨((wholeGaussianWeight_measurable α (by linarith)).mul
      (((continuous_const : Continuous (fun _ : Space4 => d)).mul continuous_norm).measurable.exp)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact (by simpa only [Real.enorm_of_nonneg (hw₀ _), w, bridgeTransferWeight] using hWI.trans_lt hB)
  have hEnv : Integrable (fun z : BridgeTransferSpaceTime => C * (‖χ z.1‖ * (w z.2.1 * w z.2.2))) :=
    (hχ.norm.mul_prod (hw.mul_prod hw)).const_mul C
  refine hEnv.mono' hF.aestronglyMeasurable (.of_forall fun z => ?_)
  by_cases ht : z.1 ∈ Icc τ T
  · rw [bridgePhysicalCutoff, norm_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (wholeGaussianWeight_nonneg _ _ _) (wholeGaussianWeight_nonneg _ _ _))]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBound z.1 ht _ _)
      (mul_nonneg (wholeGaussianWeight_nonneg _ _ _) (wholeGaussianWeight_nonneg _ _ _))) (norm_nonneg _)).trans_eq ?_
    dsimp only [w]
    ring
  · simp [bridgePhysicalCutoff, hSupport _ ht]

theorem bridgeWholeCutoff_integrable {α p τ T a b : ℝ} (hα : 0 < α) (hp : 1 < p)
    (hτ : 0 < τ) (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hχI : Integrable χ) (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    {V : Space4 → ℂ} (hVm : Measurable V) (hV : ∀ z, ‖V z‖ ≤ a + b * ‖z‖) :
    Integrable (bridgeWholeCutoff α p χ V) := by
  rw [bridgeWholeCutoff_eq ha hb hV]
  apply bridgePhysicalCutoff_integrable (C := (33 * ((4 * Real.pi * τ) ^ 2)⁻¹ *
    Real.exp (2 * b ^ 2 * T ^ 3)) * Real.exp (2 * T * a)) (d := 2 * T * b)
    hα hp (by positivity) hχI hχSupport
  · rw [← bridgeWholeCutoff_eq ha hb hV]
    exact bridgeWholeCutoff_measurable α (by linarith) hχ hVm
  · intro t ht x y
    rw [bridgeDysonKernelPositive, if_pos (hτ.trans_le ht.1)]
    exact euclidean_dyson_positive_time_majorant V ha hb hτ ht hV x y

theorem bridgeTorusCutoff_integrable {L α p τ T a : ℝ} [hL : Fact (0 < L)]
    (hL₁ : 1 ≤ L) (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (ha : 0 ≤ a)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχI : Integrable χ)
    (hχSupport : ∀ t, t ∉ Icc τ T → χ t = 0) {U : PAMTorus L → ℂ}
    (hUm : Measurable U) (hU : ∀ z, ‖U z‖ ≤ a) :
    Integrable (bridgeTorusCutoff α p χ U) := by
  obtain ⟨K, hK, hMajor⟩ := periodic_dyson_positive_time_majorant
  rw [bridgeTorusCutoff_eq hL.out ha hU]
  apply bridgePhysicalCutoff_integrable (C := K * (τ⁻¹ ^ 2 + 1) * Real.exp (T * a)) (d := 0)
    hα hp (by norm_num) hχI hχSupport
  · rw [← bridgeTorusCutoff_eq hL.out ha hU]
    exact bridgeTorusCutoff_measurable α (by linarith) hχ hUm
  · intro t ht x y
    rw [bridgeDysonKernelPositive, if_pos (hτ.trans_le ht.1)]
    simpa only [zero_mul, Real.exp_zero, mul_one] using hMajor hL₁ ha hτ ht U hU x y

end PAM4D
