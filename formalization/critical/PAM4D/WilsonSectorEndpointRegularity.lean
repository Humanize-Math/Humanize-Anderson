import PAM4D.WilsonEndpointCumulantFTC

/-!
# Positive-time continuity and derivatives for mixed-sector endpoint cumulants
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "XT" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

def wilsonSectorSampleEndpointPath (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ)
    (A : Ω → C(XT, ℂ)) (i : V) (q : ℝ × Z) (ω : Ω) : ℂ :=
  wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i) hτ q.1
    (A ω) (q.2 (i, false)) (q.2 (i, true))

def wilsonSectorSampleEndpointTangent (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ)
    (A : Ω → C(XT, ℂ)) (i : V) (q : ℝ × Z) (ω : Ω) : ℂ :=
  uvAngledTestedVertexTangent L (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i)
    (uvBoundedComplexHeatConvolution L (τ : ℂ) hτ) (uvArityRightHeatProfile4 hτ (q.2 (i, true)))
    (q.2 (i, false)) q.1 (A ω)

set_option maxHeartbeats 600000 in
private theorem wilsonSectorVertexCoefficients_continuous {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (U : (C(XT, ℂ) →L[ℂ] C(XT, ℂ))[X]) (N : ℕ) :
    let K := angledConvolutionPath4 L hu huRe m
    let H := angledConvolutionConnector4 L hu huRe m
    let W (t : ℝ) : (C(XT, ℂ) →L[ℂ] C(XT, ℂ))[X] := finiteVertex N U (Polynomial.C (K t))
    coefficientContinuousOn (R := C(XT, ℂ) →L[ℂ] C(XT, ℂ)) W (Set.Ioi 0) ∧
      coefficientContinuousOn (R := C(XT, ℂ) →L[ℂ] C(XT, ℂ))
        (fun t ↦ W t * Polynomial.C (H t) * W t) (Set.Ioi 0) := by
  intro K H W
  have hK : ContinuousOn K (Set.Ioi (0 : ℝ)) := by
    intro t ht
    change ContinuousWithinAt (angledConvolutionPath4 L hu huRe m) (Set.Ioi (0 : ℝ)) t
    have hD := angledConvolutionPath4_hasDerivAt L hu huRe m (s := t) (show 0 < t from ht)
    exact (HasDerivAt.continuousAt (𝕜 := ℝ) (f := angledConvolutionPath4 L hu huRe m)
      (f' := angledConvolutionConnector4 L hu huRe m t) hD).continuousWithinAt
  have hH : ContinuousOn H (Set.Ioi 0) := fun t ht ↦
    (angledConvolutionConnector4_continuousAt L hu huRe m ht).continuousWithinAt
  have hW := coefficientContinuousOn.finiteVertex (R := C(XT, ℂ) →L[ℂ] C(XT, ℂ))
    (K := K) (s := Set.Ioi (0 : ℝ)) hK N U
  have hC : coefficientContinuousOn (R := C(XT, ℂ) →L[ℂ] C(XT, ℂ))
      (fun t ↦ Polynomial.C (H t)) (Set.Ioi 0) :=
    coefficientContinuousOn.C (K := H) hH
  simpa only [W] using And.intro hW ((hW.mul hC).mul hW)

set_option maxHeartbeats 600000 in
/-- The local sample and tangent envelopes hold uniformly in the complete
physical endpoint configuration. Both sampled maps are continuous in the
positive heat cutoff and all exterior variables. -/
theorem wilsonSectorSampleEndpointControl (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {τ : ℝ} (hτ : 0 < τ)
    (A : Ω → C(XT, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s) :
    let X := wilsonSectorSampleEndpointPath u m hu huRe G Q M n hτ A
    let D := wilsonSectorSampleEndpointTangent u m hu huRe G Q M n hτ A
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : Ω → ℝ,
      (∀ j, Integrable (fun ω ↦ B ω ^ j) P) ∧
      (∀ i q, Measurable (X i q) ∧ Measurable (D i q)) ∧
      (∀ i ω, ContinuousOn (fun q ↦ X i q ω) (Set.Ioi 0 ×ˢ Set.univ) ∧
        ContinuousOn (fun q ↦ D i q ω) (Set.Ioi 0 ×ˢ Set.univ)) ∧
      (∀ i q, q.1 ∈ Metric.ball s ε → ∀ ω, ‖X i q ω‖ ≤ B ω ∧ ‖D i q ω‖ ≤ B ω) ∧
      (∀ i t z ω, 0 < t → HasDerivAt (fun v ↦ X i (v, z) ω) (D i (t, z) ω) t) := by
  intro X D
  let K (i : V) := angledConvolutionPath4 L (hu i) (huRe i) (m i)
  let H (i : V) := angledConvolutionConnector4 L (hu i) (huRe i) (m i)
  let k (i : V) := ‖K i s‖ + 1
  let h (i : V) := ‖H i s‖ + 1
  have hLoc (i : V) : ∀ᶠ t in 𝓝 s, ‖K i t‖ ≤ k i ∧ ‖H i t‖ ≤ h i := by
    have hK := HasDerivAt.continuousAt (f := K i) (f' := H i s)
      (angledConvolutionPath4_hasDerivAt L (hu i) (huRe i) (m i) hs)
    have hH := angledConvolutionConnector4_continuousAt L (hu i) (huRe i) (m i) hs
    have hKs : Iio (k i) ∈ 𝓝 ‖K i s‖ := Iio_mem_nhds (lt_add_one _)
    have hHs : Iio (h i) ∈ 𝓝 ‖H i s‖ := Iio_mem_nhds (lt_add_one _)
    exact ((hK.norm.tendsto.eventually hKs).and (hH.norm.tendsto.eventually hHs)).mono
      (fun _ q ↦ ⟨le_of_lt q.1, le_of_lt q.2⟩)
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hLoc)
  have hNh {t : ℝ} (ht : t ∈ Metric.ball s ε) : ∀ i, ‖K i t‖ ≤ k i ∧ ‖H i t‖ ≤ h i := hN ht
  let V₀ (i : V) (t : ℝ) (a : C(XT, ℂ)) := finiteVertex (M i + 1) (uvBoundedPotential a (G i) (Q i)) (C (K i t))
  let V₁ (i : V) (t : ℝ) (a : C(XT, ℂ)) := V₀ i t a * C (H i t) * V₀ i t a
  have hCoeff (i : V) := uvBoundedVertexCoefficient_local_envelope (T := XT)
    (G i) (Q i) (M i) (K i) (H i)
    (le_add_of_nonneg_left (norm_nonneg _) : 1 ≤ k i) (le_add_of_nonneg_left (norm_nonneg _) : 1 ≤ h i)
    (fun t ht ↦ (hNh ht i).1) (fun t ht ↦ (hNh ht i).2)
  choose c hc d hB using fun i ↦ (hCoeff i).2
  let S := uvBoundedComplexHeatConvolution L (τ : ℂ) hτ
  let f (z : XT) := uvArityRightHeatProfile4 hτ z
  let A₀ := ‖S‖ * ‖wilsonEndpointHeatProfile (L := L) hτ‖
  have hA₀ : 0 ≤ A₀ := mul_nonneg (norm_nonneg S) (norm_nonneg (wilsonEndpointHeatProfile hτ))
  have hfB (z : XT) : ‖f z‖ ≤ ‖wilsonEndpointHeatProfile (L := L) hτ‖ := by
    let M := wilsonEndpointHeatProfile (L := L) hτ
    apply (ContinuousMap.norm_le (f z) (norm_nonneg M)).mpr
    intro x
    change ‖M (z - x)‖ ≤ ‖M‖
    exact M.norm_coe_le_norm _
  let C₀ := 1 + ∑ i, A₀ * c i
  let D₀ := ∑ i, d i
  let B (ω : Ω) := C₀ * (1 + ‖A ω‖) ^ D₀
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg hA₀ (zero_le_one.trans (hc i)))
  have hcLe (i : V) : A₀ * c i ≤ C₀ :=
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg hA₀ (zero_le_one.trans (hc j))) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hdLe (i : V) : d i ≤ D₀ :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)
  let eval (i : V) (z : Z) := (ContinuousMap.evalCLM ℂ (z (i, false))).comp
    (S.comp (ContinuousLinearMap.apply ℂ C(XT, ℂ) (f (z (i, true)))))
  have hEval (i : V) (z : Z) (D : C(XT, ℂ) →L[ℂ] C(XT, ℂ)) : ‖eval i z D‖ ≤ A₀ * ‖D‖ := by
    let x := z (i, false)
    let y := z (i, true)
    change ‖S (D (f y)) x‖ ≤ _
    calc
      _ ≤ ‖S (D (f y))‖ := (S (D (f y))).norm_coe_le_norm x
      _ ≤ ‖S‖ * ‖D (f y)‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (‖D‖ * ‖f y‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖S‖ * (‖D‖ * ‖wilsonEndpointHeatProfile (L := L) hτ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfB y) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp [A₀]; ring
  refine ⟨ε, hε, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [B, mul_pow, ← pow_mul] using (hMom (D₀ * j)).const_mul (C₀ ^ j)
  · intro i q
    exact ⟨(((eval i q.2).continuous.comp ((hCoeff i).1 q.1 (n i)).1).comp_stronglyMeasurable hA).measurable,
      (((eval i q.2).continuous.comp ((hCoeff i).1 q.1 (n i)).2).comp_stronglyMeasurable hA).measurable⟩
  · intro i ω
    obtain ⟨hV₀, hV₁⟩ := wilsonSectorVertexCoefficients_continuous (hu i) (huRe i) (m i)
      (uvBoundedPotential (A ω) (G i) (Q i)) (M i + 1)
    let U : Set (ℝ × Z) := Set.Ioi 0 ×ˢ Set.univ
    have hFrst : MapsTo (Prod.fst : ℝ × Z → ℝ) U (Set.Ioi 0) := fun _ hq ↦ hq.1
    have hfC : Continuous (fun q : ℝ × Z ↦ f (q.2 (i, true))) :=
      (wilsonEndpointRightHeat_continuous hτ).comp ((continuous_apply (i, true)).comp continuous_snd)
    have hxC : Continuous (fun q : ℝ × Z ↦ q.2 (i, false)) := (continuous_apply _).comp continuous_snd
    have hEvalC (U₀ : ℝ → C(XT, ℂ) →L[ℂ] C(XT, ℂ)) (hU₀ : ContinuousOn U₀ (Set.Ioi 0)) :
        ContinuousOn (fun q : ℝ × Z ↦ S (U₀ q.1 (f (q.2 (i, true)))) (q.2 (i, false))) U := by
      have hTest := (hU₀.comp continuous_fst.continuousOn hFrst).clm_apply hfC.continuousOn
      exact continuous_eval.comp_continuousOn ((S.continuous.comp_continuousOn hTest).prodMk hxC.continuousOn)
    exact ⟨hEvalC (fun t ↦ (V₀ i t (A ω)).coeff (n i)) (hV₀ (n i)),
      hEvalC (fun t ↦ (V₁ i t (A ω)).coeff (n i)) (hV₁ (n i))⟩
  · intro i q hq ω
    have hp : 1 ≤ 1 + ‖A ω‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hCompare : A₀ * (c i * (1 + ‖A ω‖) ^ d i) ≤ B ω := by
      rw [← mul_assoc]
      exact mul_le_mul (hcLe i) (pow_le_pow_right₀ hp (hdLe i))
        (pow_nonneg (zero_le_one.trans hp) _) (zero_le_one.trans hC₀)
    have hBv := hB i q.1 hq (A ω) (n i) (hn i)
    exact ⟨(hEval i q.2 _).trans ((mul_le_mul_of_nonneg_left hBv.1 hA₀).trans hCompare),
      (hEval i q.2 _).trans ((mul_le_mul_of_nonneg_left hBv.2 hA₀).trans hCompare)⟩
  · intro i t z ω ht
    exact angledSmoothedVertexCoefficient_hasDerivAt L (hu i) (huRe i) (m i) (by have := hn i; omega)
      (A ω) (hG i) (hQ i) S (f (z (i, true))) (z (i, false)) ht

def wilsonSectorStochasticEndpointPath (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ) (A : Ω → C(XT, ℂ))
    (q : ℝ × Z) : ℂ :=
  uvOrderedCumulant P (fun i ↦ wilsonSectorSampleEndpointPath u m hu huRe G Q M n hτ A i q)

def wilsonSectorStochasticEndpointTangent (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ) (A : Ω → C(XT, ℂ))
    (q : ℝ × Z) : ℂ :=
  ∑ i, uvOrderedCumulant P
    (update (fun j ↦ wilsonSectorSampleEndpointPath u m hu huRe G Q M n hτ A j q) i
      (wilsonSectorSampleEndpointTangent u m hu huRe G Q M n hτ A i q))

set_option maxHeartbeats 600000 in
theorem wilsonSectorStochasticEndpointPath_regular (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {τ : ℝ} (hτ : 0 < τ)
    (A : Ω → C(XT, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) :
    let F := wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hτ A
    let Y := wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n hτ A
    ContinuousOn F (Set.Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn Y (Set.Ioi 0 ×ˢ Set.univ) ∧
      ∀ t > 0, ∀ z, HasDerivAt (fun s ↦ F (s, z)) (Y (t, z)) t := by
  intro F Y
  let X := wilsonSectorSampleEndpointPath u m hu huRe G Q M n hτ A
  let D := wilsonSectorSampleEndpointTangent u m hu huRe G Q M n hτ A
  have hLoc (q : ℝ × Z) (hq : q ∈ Set.Ioi 0 ×ˢ Set.univ) : ContinuousAt F q ∧ ContinuousAt Y q := by
    obtain ⟨ε, hε, B, hPow, hM, hC, hB, hD⟩ :=
      wilsonSectorSampleEndpointControl u m hu huRe hG hQ M n hn hτ A hA hMom hq.1
    let U : Set (ℝ × Z) := (Metric.ball q.1 ε ∩ Set.Ioi 0) ×ˢ Set.univ
    have hU : IsOpen U := (Metric.isOpen_ball.inter isOpen_Ioi).prod isOpen_univ
    have hqU : q ∈ U := ⟨⟨Metric.mem_ball_self hε, hq.1⟩, mem_univ _⟩
    have hSub : U ⊆ Set.Ioi 0 ×ˢ (Set.univ : Set Z) := fun _ h ↦ ⟨h.1.2, h.2⟩
    have hCF : ContinuousOn F U := uvOrderedCumulant_continuousOn_of_sample_envelope X hPow
      (fun i ω ↦ ((hC i ω).1).mono hSub) (fun i q ↦ (hM i q).1) (fun i q hq ↦ (hB i q hq.1.1 · |>.1))
    have hCY : ContinuousOn Y U := by
      unfold Y wilsonSectorStochasticEndpointTangent
      apply continuousOn_finset_sum
      intro i _
      let Fᵢ (j : V) (q : ℝ × Z) := update (fun k ↦ X k q) i (D i q) j
      apply uvOrderedCumulant_continuousOn_of_sample_envelope Fᵢ hPow
      · intro j ω
        by_cases h : j = i
        · subst j
          simpa only [Fᵢ, update_self] using ((hC i ω).2).mono hSub
        · simpa only [Fᵢ, update_of_ne h] using ((hC j ω).1).mono hSub
      · intro j q
        by_cases h : j = i
        · subst j
          simpa only [Fᵢ, update_self] using (hM i q).2
        · simpa only [Fᵢ, update_of_ne h] using (hM j q).1
      · intro j q hq ω
        by_cases h : j = i
        · subst j
          simpa only [Fᵢ, update_self] using (hB i q hq.1.1 ω).2
        · simpa only [Fᵢ, update_of_ne h] using (hB j q hq.1.1 ω).1
    exact ⟨hCF.continuousAt (hU.mem_nhds hqU), hCY.continuousAt (hU.mem_nhds hqU)⟩
  refine ⟨fun q hq ↦ (hLoc q hq).1.continuousWithinAt, fun q hq ↦ (hLoc q hq).2.continuousWithinAt, ?_⟩
  intro s hs z
  obtain ⟨ε, hε, B, hPow, hM, hC, hB, hD⟩ :=
    wilsonSectorSampleEndpointControl u m hu huRe hG hQ M n hn hτ A hA hMom hs
  let e := min ε s
  have he : 0 < e := lt_min hε hs
  have eh (r : ℝ) (hr : r ∈ Metric.ball s e) : r ∈ Metric.ball s ε ∧ 0 < r := by
    refine ⟨Metric.ball_subset_ball (min_le_left _ _) hr, ?_⟩
    have h := Metric.ball_subset_ball (min_le_right ε s) hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
    linarith [h.1]
  exact uvOrderedCumulant_hasDerivAt_dominated (fun i r ↦ X i (r, z)) (fun i r ↦ D i (r, z)) he hPow
    (fun i r ↦ (hM i (r, z)).1) (fun i ↦ (hM i (s, z)).2)
    (fun ω r hr i ↦ hB i (r, z) (eh r hr).1 ω) (fun ω r hr i ↦ hD i r z ω (eh r hr).2)


end PAM4D
