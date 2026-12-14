import PAM4D.TaggedEndpointZeroMode
import PAM4D.UVBinaryCumulant

/-!
# Actual covariance zero mode on the common physical sample
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

private theorem covariance_integrate_product {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (μ : Measure Z) [IsFiniteMeasure μ] (P : Measure Ω) [IsFiniteMeasure P]
    (F G : Z → Ω → ℂ) (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    {BF BG : Ω → ℝ} (hBF : ∀ z ω, ‖F z ω‖ ≤ BF ω) (hBG : ∀ z ω, ‖G z ω‖ ≤ BG ω)
    (hBI : Integrable BF P) (hCI : Integrable BG P) (hBC : Integrable (fun ω => BF ω * BG ω) P) :
    (∫ z : Z × Z, uvOrderedCumulant P ![F z.1,G z.2] ∂(μ.prod μ)) =
      uvOrderedCumulant P (fun i ω => ![(∫ z, F z ω ∂μ), (∫ z, G z ω ∂μ)] i) := by
  have hFI : Integrable (Function.uncurry F) (μ.prod P) := by
    have h := (integrable_const (1 : ℝ) (μ := μ)).mul_prod hBI
    refine h.mono' hF.aestronglyMeasurable (.of_forall fun z => ?_)
    simpa only [one_mul] using hBF z.1 z.2
  have hGI : Integrable (Function.uncurry G) (μ.prod P) := by
    have h := (integrable_const (1 : ℝ) (μ := μ)).mul_prod hCI
    refine h.mono' hG.aestronglyMeasurable (.of_forall fun z => ?_)
    simpa only [one_mul] using hBG z.1 z.2
  let g (p : (Z × Z) × Ω) := F p.1.1 p.2 * G p.1.2 p.2
  have hg : Measurable g :=
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hgI : Integrable g ((μ.prod μ).prod P) := by
    have h := (integrable_const (1 : ℝ) (μ := μ.prod μ)).mul_prod hBC
    refine h.mono' hg.aestronglyMeasurable (.of_forall fun p => ?_)
    have hBG₀ : 0 ≤ BG p.2 := (norm_nonneg _).trans (hBG p.1.2 p.2)
    simp only [g, norm_mul, one_mul]
    exact mul_le_mul (hBF _ _) (hBG _ _) (norm_nonneg _) ((norm_nonneg _).trans (hBF p.1.1 p.2))
  let f₀ (z : Z) := ∫ ω, F z ω ∂P
  let g₀ (z : Z) := ∫ ω, G z ω ∂P
  have hProd : Integrable (fun z : Z × Z => f₀ z.1 * g₀ z.2) (μ.prod μ) :=
    hFI.integral_prod_left.mul_prod hGI.integral_prod_left
  simp_rw [uvOrderedCumulant_two]
  change (∫ z : Z × Z, (∫ ω, g (z,ω) ∂P) - f₀ z.1 * g₀ z.2 ∂(μ.prod μ)) = _
  rw [integral_sub hgI.integral_prod_left hProd, integral_integral_swap hgI, integral_prod_mul f₀ g₀]
  change (∫ ω, ∫ z : Z × Z, F z.1 ω * G z.2 ω ∂(μ.prod μ) ∂P) -
    (∫ z, ∫ ω, F z ω ∂P ∂μ) * (∫ z, ∫ ω, G z ω ∂P ∂μ) = _
  rw [integral_integral_swap hFI, integral_integral_swap hGI]
  have hPair (ω : Ω) : (∫ z : Z × Z, F z.1 ω * G z.2 ω ∂(μ.prod μ)) =
      (∫ z, F z ω ∂μ) * ∫ z, G z ω ∂μ :=
    integral_prod_mul (fun z => F z ω) (fun z => G z ω)
  simp_rw [hPair]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]

set_option maxHeartbeats 600000 in
/-- Joint measurability and a sample-only moment bound for the actual
Wilson endpoint profile, uniformly over both exterior endpoints. -/
theorem wilsonSmoothedVertexEndpoint_measurable_envelope {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) {M n : ℕ} (hn : n ≤ M) {t : ℝ} (ht : 0 < t) (s : ℝ)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A) :
    let F (z : PAMTorus L × PAMTorus L) (ω : Ω) := wilsonSmoothedVertexEndpoint hu huRe m G Q M n ht s (A ω) z.1 z.2
    Measurable (Function.uncurry F) ∧ ∃ c : ℝ, 0 ≤ c ∧ ∃ d : ℕ,
      ∀ z ω, ‖F z ω‖ ≤ c * (1 + ‖A ω‖) ^ d := by
  intro F
  let T := PAMTorus L
  letI : MeasurableSpace C(T, ℂ) := borel _
  letI : BorelSpace C(T, ℂ) := ⟨rfl⟩
  let K := angledConvolutionPath4 L hu huRe m s
  let U (a : C(T, ℂ)) := (finiteVertex (M + 1) (uvBoundedPotential a G Q) (C K)).coeff n
  let R := uvArityRightHeatProfile4 (L := L) ht
  let S := uvBoundedComplexHeatConvolution L (t : ℂ) ht
  obtain ⟨hU,c,hc,d,hD⟩ := uvBoundedVertexCoefficient_local_envelope (T := T) G Q M
    (fun _ => K) (fun _ => 0) (s := 0) (ε := 1) (k := 1 + ‖K‖) (h := 1)
    (le_add_of_nonneg_right (norm_nonneg K)) le_rfl (fun _ _ => le_add_of_nonneg_left zero_le_one)
    (fun _ _ => by simp)
  have hUc : Continuous U := (hU 0 n).1
  have hR : Continuous R := uvArityRightHeatProfile4_continuous ht
  have hEval : Continuous (fun p : C(T, ℂ) × T => p.1 p.2) := continuous_eval
  let W (p : (T × T) × C(T, ℂ)) := S (U p.2 (R p.1.2)) p.1.1
  have hW : Continuous W := hEval.comp
    ((S.continuous.comp ((hUc.comp continuous_snd).clm_apply (hR.comp (continuous_snd.comp continuous_fst)))).prodMk
      (continuous_fst.comp continuous_fst))
  have hLift : Measurable (fun z : (T × T) × Ω => (z.1, A z.2)) :=
    measurable_fst.prodMk (hA.measurable.comp measurable_snd)
  have hFM : Measurable (Function.uncurry F) := by
    change Measurable (W ∘ (fun z : (T × T) × Ω => (z.1, A z.2)))
    exact hW.measurable.comp hLift
  obtain ⟨b,hb⟩ := (isCompact_range hR.norm).bddAbove
  have hb₀ : 0 ≤ b := (norm_nonneg (R 0)).trans (hb (mem_range_self 0))
  refine ⟨hFM, ‖S‖ * c * b, by positivity, d, fun z ω => ?_⟩
  have hUb : ‖U (A ω)‖ ≤ c * (1 + ‖A ω‖) ^ d := (hD 0 (Metric.mem_ball_self zero_lt_one) (A ω) n hn).1
  change ‖S (U (A ω) (R z.2)) z.1‖ ≤ _
  calc
    _ ≤ ‖S (U (A ω) (R z.2))‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖S‖ * (‖U (A ω)‖ * ‖R z.2‖) :=
      ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((U (A ω)).le_opNorm _) (norm_nonneg S)))
    _ ≤ ‖S‖ * ((c * (1 + ‖A ω‖) ^ d) * b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hUb (hb (mem_range_self _)) (norm_nonneg _) (by positivity)) (norm_nonneg S)
    _ = _ := by ring

/-- The integrated actual frozen-radius covariance is exactly the
unsmoothed pair of integrated operator matrix elements. Each block
uses the same physical sample all the way through Fubini. -/
theorem wilsonSmoothedVertexEndpoint_zeroMode_covariance {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ) (n : Fin 2 → Fin (M + 1))
    {t : ℝ} (ht : 0 < t) (s : ℝ) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) :
    let T := PAMTorus L
    let μ : Measure (T × T) := volume.prod volume
    let F (i : Fin 2) (p : T × T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) M (n i : ℕ) ht s (A ω) p.1 p.2
    let W (i : Fin 2) (ω : Ω) := finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (angledConvolutionPath4 L hu huRe (m i) s))
    (∫ z : (T × T) × (T × T), uvOrderedCumulant P ![F 0 z.1,F 1 z.2] ∂(μ.prod μ)) =
      uvOrderedCumulant P (fun i ω => ∫ y, ((W i ω).coeff (n i : ℕ) (1 : C(T, ℂ))) y) := by
  intro T μ F W
  have h (i : Fin 2) := wilsonSmoothedVertexEndpoint_measurable_envelope hu huRe (m i) (G i) (Q i)
    (Nat.le_of_lt_succ (n i).isLt) ht s A hA
  obtain ⟨hF,c,hc,d,hD⟩ := h 0
  obtain ⟨hG,e,he,f,hF'⟩ := h 1
  let B (ω : Ω) := c * (1 + ‖A ω‖) ^ d
  let C₀ (ω : Ω) := e * (1 + ‖A ω‖) ^ f
  have hI : Integrable (fun ω => B ω * C₀ ω) P := by
    have h := (hMom (d + f)).const_mul (c * e)
    simp only [pow_add] at h
    exact h.congr (.of_forall fun ω => by dsimp [B,C₀]; ring)
  have hCov := covariance_integrate_product μ P (F 0) (F 1) hF hG hD hF' ((hMom d).const_mul c)
    ((hMom f).const_mul e) hI
  refine hCov.trans (congrArg (uvOrderedCumulant P) ?_)
  funext i ω
  have hMode (i : Fin 2) := wilsonSmoothedVertexEndpoint_prod_integral_zero hu huRe (m i) (G i) (Q i)
    M (n i : ℕ) ht s (A ω)
  fin_cases i
  · exact hMode 0
  · exact hMode 1

end PAM4D
