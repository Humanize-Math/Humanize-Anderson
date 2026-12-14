import PAM4D.TorusTerminalNormalization
import PAM4D.WilsonEndpointPathRegularity
import PAM4D.WilsonClock

/-!
# Actual terminal limit of the constant-mode mean coefficients
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => (C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ))

def wilsonExpectedOperatorMean (A : Ω → C(T, ℂ)) (G Q : ℂ[X]) (M n : ℕ) (K : Op) : ℂ :=
  ∫ ω, (∫ y : T, ((finiteVertex (M + 1) (uvBoundedPotential (A ω) G Q) (C K)).coeff n (1 : C(T, ℂ))) y) ∂P

private theorem wilsonFiniteVertex_coefficient_operator_continuous {R : Type*} [NormedRing R]
    (N n : ℕ) (U : R[X]) : Continuous (fun K : R ↦ (finiteVertex N U (C K)).coeff n) := by
  have hK : ContinuousOn (id : R → R) univ := continuous_id.continuousOn
  exact continuous_iff_continuousOn_univ.mpr ((coefficientContinuousOn.finiteVertex hK N U) n)

set_option maxHeartbeats 850000 in
theorem wilsonExpectedOperatorMean_tendsto (A : Ω → C(T, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) (G Q : ℂ[X]) (M n : ℕ) (hn : n ≤ M)
    {l : Filter ℝ} [l.IsCountablyGenerated] {s : ℝ} (hl : l ≤ 𝓝 s)
    {K : ℝ → Op} {K₀ : Op} (hK : Tendsto K l (𝓝 K₀)) :
    Tendsto (fun v ↦ wilsonExpectedOperatorMean (P := P) A G Q M n (K v)) l
      (𝓝 (wilsonExpectedOperatorMean (P := P) A G Q M n K₀)) := by
  let C₀ := ‖K₀‖ + 1
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_left (norm_nonneg _)
  let K' (v : ℝ) : Op := if ‖K v‖ ≤ C₀ then K v else 0
  have hK' (v : ℝ) : ‖K' v‖ ≤ C₀ := by
    by_cases h : ‖K v‖ ≤ C₀
    · simpa only [K', if_pos h] using h
    · simpa only [K', if_neg h, norm_zero] using zero_le_one.trans hC₀
  let E : Op →L[ℂ] ℂ := torusContinuousIntegral.comp (ContinuousLinearMap.apply ℂ C(T, ℂ) 1)
  let V (K : Op) (a : C(T,ℂ)) := (finiteVertex (M + 1) (uvBoundedPotential a G Q) (C K)).coeff n
  let f (v : ℝ) (ω : Ω) := E (V (K v) (A ω))
  let f₀ (ω : Ω) := E (V K₀ (A ω))
  have hMeas (v : ℝ) : AEStronglyMeasurable (f v) P := by
    have hEnv := uvBoundedVertexCoefficient_local_envelope G Q M (fun _ ↦ K v) (fun _ ↦ 0)
      (s := 0) (ε := 1) (k := ‖K v‖ + 1) (h := 1) (le_add_of_nonneg_left (norm_nonneg _)) le_rfl
      (fun _ _ ↦ le_add_of_nonneg_right zero_le_one) (fun _ _ ↦ by simp)
    exact (E.continuous.comp_stronglyMeasurable ((hEnv.1 0 n).1.comp_stronglyMeasurable hAM)).aestronglyMeasurable
  have hEnv := uvBoundedVertexCoefficient_local_envelope G Q M K' (fun _ ↦ 0)
    (s := s) (ε := 1) (k := C₀) (h := 1) hC₀ le_rfl (fun v _ ↦ hK' v) (fun _ _ ↦ by simp)
  obtain ⟨B,hB,d,hV⟩ := hEnv.2
  have hNear : ∀ᶠ v in l, v ∈ Metric.ball s 1 := hl (Metric.ball_mem_nhds s zero_lt_one)
  have hKBound : ∀ᶠ v in l, ‖K v‖ ≤ C₀ :=
    (hK.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ hv ↦ hv.le
  have hBound : ∀ᶠ v in l, ∀ᵐ ω ∂P, ‖f v ω‖ ≤ (‖E‖ * B) * (1 + ‖A ω‖) ^ d := by
    filter_upwards [hNear,hKBound] with v hv hKv
    refine .of_forall fun ω ↦ (E.le_opNorm _).trans ?_
    have h := (hV v hv (A ω) n hn).1
    change ‖V (K' v) (A ω)‖ ≤ B * (1 + ‖A ω‖) ^ d at h
    rw [show K' v = K v from if_pos hKv] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg E)).trans_eq (by ring)
  have hConv (ω : Ω) : Tendsto (fun v ↦ f v ω) l (𝓝 (f₀ ω)) := by
    have hV' : Continuous (fun J : Op ↦ V J (A ω)) :=
      wilsonFiniteVertex_coefficient_operator_continuous (R := Op) (M + 1) n (uvBoundedPotential (A ω) G Q)
    exact (E.continuous.comp hV').continuousAt.tendsto.comp hK
  have h := tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (‖E‖ * B) * (1 + ‖A ω‖) ^ d)
    (.of_forall hMeas) hBound ((hMom d).const_mul _) (.of_forall hConv)
  simpa only [wilsonExpectedOperatorMean, f, f₀, E, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    torusContinuousIntegral_apply, V] using h

set_option maxHeartbeats 900000 in
theorem wilsonNormalizedMean_tendsto_terminal_zero [IsProbabilityMeasure P] (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M₀ : ℝ} (hφ : Measurable φ) (hM₀ : ∀ a, |φ a| ≤ M₀)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM₀ a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re)
    (N n : ℕ) (hn : n ≤ N) (hn₀ : 0 < n) (g ε ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    let K₀ := angledConvolutionResolvent4 L hu huRe m hm
    let Q := stochasticNormalizedBarePolynomial A hAM hMom (0 : T) N K₀ g
    Tendsto (fun t ↦ wilsonExpectedOperatorMean (P := P) A (monomial 1 (g : ℂ)) Q N n
      (angledConvolutionPath4 L hu huRe m (wilsonHeatTime ε ρ γ t))) (𝓝[<] wilsonFullEnd ε ρ γ) (𝓝 0) := by
  intro K₀ Q
  have hLimit := wilsonExpectedOperatorMean_tendsto A hAM hMom (monomial 1 (g : ℂ)) Q N n hn
    nhdsWithin_le_nhds (angledConvolutionPath4_wilson_terminal L hu huRe m hm ε ρ γ hγ)
  have hZero : wilsonExpectedOperatorMean (P := P) A (monomial 1 (g : ℂ)) Q N n K₀ = 0 :=
    torusTerminalVertex_integrated_mean_zero W hφ hM₀ ξ hξ hV A hA hAM hMom (angledResolventHeat4 L u m)
      (angledResolventHeat4_measurable hu huRe) (angledResolventHeat4_integrable L hu huRe m hm) N n g hn hn₀
  rwa [hZero] at hLimit

end PAM4D
