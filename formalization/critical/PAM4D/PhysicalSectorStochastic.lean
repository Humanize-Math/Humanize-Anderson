import PAM4D.PhysicalStochasticTransformed

/-!
# Exact mixed-ray stochastic derivative and connector splitting
-/

open Finset Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}
  (L : ℝ) [Fact (0 < L)] (u : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)

set_option maxHeartbeats 500000 in
/-- A single moment envelope controls finitely many physical test paths
and their tangents throughout a common positive-time neighborhood. -/
theorem uvSectorAngledTestedVertex_sample_control (m : V → ℂ) {G Q : V → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (J : V → C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (f : V → C(PAMTorus L, ℂ)) (x : V → PAMTorus L)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s) :
    let X (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexPath L (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) t (A ω)
    let Y (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexTangent L (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) t (A ω)
    ∃ (ε : ℝ) (B : Ω → ℝ), 0 < ε ∧ (∀ ω, 1 + ‖A ω‖ ≤ B ω) ∧
      (∀ d : ℕ, Integrable (fun ω ↦ B ω ^ d) P) ∧
      (∀ i t, Measurable (X i t)) ∧ (∀ i t, Measurable (Y i t)) ∧
      (∀ ω t, t ∈ Metric.ball s ε → ∀ i, ‖X i t ω‖ ≤ B ω ∧ ‖Y i t ω‖ ≤ B ω) ∧
      (∀ ω t, t ∈ Metric.ball s ε → ∀ i, HasDerivAt (fun r ↦ X i r ω) (Y i t ω) t) := by
  intro X Y
  let K (i : V) := angledConvolutionPath4 L (hu i) (huRe i) (m i)
  let H (i : V) := angledConvolutionConnector4 L (hu i) (huRe i) (m i)
  let k (i : V) := ‖K i s‖ + 1
  let h (i : V) := ‖H i s‖ + 1
  have hLoc (i : V) : ∀ᶠ t in 𝓝 s, ‖K i t‖ ≤ k i ∧ ‖H i t‖ ≤ h i := by
    have hKd := angledConvolutionPath4_hasDerivAt L (hu i) (huRe i) (m i) hs
    have hK := HasDerivAt.continuousAt
      (f := angledConvolutionPath4 L (hu i) (huRe i) (m i))
      (f' := angledConvolutionConnector4 L (hu i) (huRe i) (m i) s) (x := s) hKd
    have hH := angledConvolutionConnector4_continuousAt L (hu i) (huRe i) (m i) hs
    have hkS : Iio (k i) ∈ 𝓝 ‖K i s‖ := Iio_mem_nhds (lt_add_one _)
    have hhS : Iio (h i) ∈ 𝓝 ‖H i s‖ := Iio_mem_nhds (lt_add_one _)
    exact ((hK.norm.tendsto.eventually hkS).and (hH.norm.tendsto.eventually hhS)).mono
      (fun _ q ↦ ⟨le_of_lt q.1, le_of_lt q.2⟩)
  have hPos : ∀ᶠ t in 𝓝 s, 0 < t := Ioi_mem_nhds hs
  have hLocAll : ∀ᶠ t in 𝓝 s, ∀ i, ‖K i t‖ ≤ k i ∧ ‖H i t‖ ≤ h i :=
    eventually_all.mpr hLoc
  obtain ⟨ε, hε, hNeighborhood⟩ := Metric.mem_nhds_iff.mp (hPos.and hLocAll)
  have hNb {t : ℝ} (ht : t ∈ Metric.ball s ε) : 0 < t ∧ ∀ i, ‖K i t‖ ≤ k i ∧ ‖H i t‖ ≤ h i :=
    hNeighborhood ht
  let W (i : V) (t : ℝ) (a : C(PAMTorus L, ℂ)) :=
    finiteVertex (M i + 1) (uvBoundedPotential a (G i) (Q i)) (C (K i t))
  let D (i : V) (t : ℝ) (a : C(PAMTorus L, ℂ)) := W i t a * C (H i t) * W i t a
  have hCoeff (i : V) := uvBoundedVertexCoefficient_local_envelope (T := PAMTorus L)
    (G i) (Q i) (M i) (K i) (H i)
    (le_add_of_nonneg_left (norm_nonneg (K i s))) (le_add_of_nonneg_left (norm_nonneg (H i s)))
    (fun t ht ↦ (hNb ht).2 i |>.1) (fun t ht ↦ (hNb ht).2 i |>.2)
  choose c hc d hBounds using fun i ↦ (hCoeff i).2
  let eval (i : V) := (ContinuousMap.evalCLM ℂ (x i)).comp
    ((J i).comp (ContinuousLinearMap.apply ℂ C(PAMTorus L, ℂ) (f i)))
  let C₁ := 1 + ∑ i, ‖eval i‖ * c i
  let D₁ := 1 + ∑ i, d i
  let B (ω : Ω) := C₁ * (1 + ‖A ω‖) ^ D₁
  have hC₁ : 1 ≤ C₁ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (zero_le_one.trans (hc i)))
  have hcLe (i : V) : ‖eval i‖ * c i ≤ C₁ :=
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (norm_nonneg (eval j)) (zero_le_one.trans (hc j)))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hdLe (i : V) : d i ≤ D₁ :=
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Nat.zero_le _))
  have hPow (q : ℕ) : Integrable (fun ω ↦ B ω ^ q) P := by
    simpa only [B, mul_pow, ← pow_mul] using (hMom (D₁ * q)).const_mul (C₁ ^ q)
  refine ⟨ε, B, hε, ?_, hPow, ?_, ?_, ?_, ?_⟩
  · intro ω
    have hA₁ : 1 ≤ 1 + ‖A ω‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hD₁ : 1 ≤ D₁ := le_add_of_nonneg_right (Nat.zero_le _)
    have hPower : 1 + ‖A ω‖ ≤ (1 + ‖A ω‖) ^ D₁ := by
      simpa only [pow_one] using pow_le_pow_right₀ hA₁ hD₁
    exact hPower.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hA₁) _) hC₁)
  · intro i t
    change Measurable (fun ω ↦ eval i ((W i t (A ω)).coeff (n i)))
    exact (((eval i).continuous.comp ((hCoeff i).1 t (n i)).1).comp_stronglyMeasurable hA).measurable
  · intro i t
    change Measurable (fun ω ↦ eval i ((D i t (A ω)).coeff (n i)))
    exact (((eval i).continuous.comp ((hCoeff i).1 t (n i)).2).comp_stronglyMeasurable hA).measurable
  · intro ω t ht i
    have hA₁ : 1 ≤ 1 + ‖A ω‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hCompare :
        ‖eval i‖ * (c i * (1 + ‖A ω‖) ^ d i) ≤ B ω := by
      rw [← mul_assoc]
      exact mul_le_mul (hcLe i) (pow_le_pow_right₀ hA₁ (hdLe i))
        (pow_nonneg (zero_le_one.trans hA₁) _) (zero_le_one.trans hC₁)
    change ‖eval i ((W i t (A ω)).coeff (n i))‖ ≤ B ω ∧ ‖eval i ((D i t (A ω)).coeff (n i))‖ ≤ B ω
    exact ⟨((eval i).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((hBounds i t ht (A ω) (n i) (hn i)).1) (norm_nonneg _)).trans hCompare),
      ((eval i).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((hBounds i t ht (A ω) (n i) (hn i)).2) (norm_nonneg _)).trans hCompare)⟩
  · intro ω t ht i
    exact angledSmoothedVertexCoefficient_hasDerivAt L (hu i) (huRe i) (m i) (by have := hn i; omega)
      (A ω) (hG i) (hQ i) (J i) (f i) (x i) (hNb ht).1


variable [IsProbabilityMeasure P]

local instance sectorTransformedSourceVolumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

set_option maxHeartbeats 800000 in
/-- The derivative of the stochastic cumulant of actual smoothed
physical coefficients, fully split into the daughter cumulants integrated
over the two Haar connector endpoints. All probability integrations use
the original continuous sample and its supremum moments. -/
theorem uvSectorAngledSmoothedVertexCumulant_hasDerivAt_transformedConnector
    (m : V → ℂ) {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s)
    (T : V → C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (H : V → PAMTorus L → ℂ)
    (hHM : ∀ i, Measurable (H i)) (hHI : ∀ i, Integrable (H i))
    (hPair : ∀ i (l r : C(PAMTorus L, ℂ)),
      (∫ z : PAMTorus L × PAMTorus L,
        l z.1 * angledHeatPathIntegrand4 L (u i) (m i) s (z.1 - z.2) * r z.2 ∂(volume.prod volume)) =
      ∫ z : PAMTorus L × PAMTorus L, T i l z.1 * H i (z.1 - z.2) * T i r z.2 ∂(volume.prod volume)) :
    let X (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexPath L (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i)
        (uvBoundedConvolution volume (J i) (hJI i)) (f i) (x i) t (A ω)
    let I (i : V) := {ij // ij ∈ antidiagonal (n i)}
    let W (i : V) (a : C(PAMTorus L, ℂ)) :=
      finiteVertex (M i + 1) (uvBoundedPotential a (G i) (Q i))
        (C (angledConvolutionPath4 L (hu i) (huRe i) (m i) s))
    let F (i : V) (j : I i) (z : PAMTorus L × PAMTorus L) (ω : Ω) :=
      T i (uvReverseVertexCoefficient volume (angledHeatPath4_integrable L (hu i) (huRe i) (m i) s)
        (A ω) 1 (uvAnchoredSmoothingProfile L (J i) (x i)) (G i) (-Q i) (M i) j.1.1) z.1 *
        H i (z.1 - z.2)
    let G₁ (i : V) (j : I i) (z : PAMTorus L × PAMTorus L) (ω : Ω) :=
      T i ((W i (A ω)).coeff j.1.2 (f i)) z.2
    ∃ (B : Ω → ℝ) (hB : ∀ ω, 1 ≤ B ω) (hPow : ∀ d : ℕ, Integrable (fun ω ↦ B ω ^ d) P)
        (Z : V → momentEnvelopeAlgebra B hB)
        (left right : ∀ i, I i → PAMTorus L × PAMTorus L → momentEnvelopeAlgebra B hB),
      (∀ i ω, (Z i).1 ω = X i s ω) ∧
      (∀ i j z ω, (left i j z).1 ω = F i j z ω ∧ (right i j z).1 ω = G₁ i j z ω) ∧
      HasDerivAt (fun t ↦ uvOrderedCumulant P (fun i ↦ X i t))
        (∑ i, ∫ z : PAMTorus L × PAMTorus L, ∑ j : I i,
          cumulantConnectorSource (momentEnvelopeExpectation hPow) Z i (left i j z) (right i j z)
          ∂(volume.prod volume)) s := by
  intro X I W F G₁
  letI (i : V) : Fintype (I i) := (inferInstance : Fintype {ij : ℕ × ℕ // ij ∈ antidiagonal (n i)})
  let Zspace := PAMTorus L × PAMTorus L
  let ν : Measure Zspace := volume.prod volume
  let Y (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexTangent L (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i)
        (uvBoundedConvolution volume (J i) (hJI i)) (f i) (x i) t (A ω)
  obtain ⟨ε, B, hε, hB₀, hPow, hX, hY, hBounds, hd⟩ :=
    uvSectorAngledTestedVertex_sample_control L u hu huRe m hG hQ M n hn
      (fun i ↦ uvBoundedConvolution volume (J i) (hJI i)) f x A hA hMom hs
  have hB (ω : Ω) : 1 ≤ B ω := (le_add_of_nonneg_right (norm_nonneg _)).trans (hB₀ ω)
  let l (i : V) := uvAnchoredSmoothingProfile L (J i) (x i)
  let K (i : V) := angledHeatPath4 L (u i) (m i) s
  let hKI (i : V) := angledHeatPath4_integrable L (hu i) (huRe i) (m i) s
  let LF₀ (i : V) (j : ℕ) (a : C(PAMTorus L, ℂ)) :=
    uvReverseVertexCoefficient volume (hKI i) a 1 (l i) (G i) (-Q i) (M i) j
  let RF₀ (i : V) (j : ℕ) (a : C(PAMTorus L, ℂ)) := (W i a).coeff j (f i)
  let LF (i : V) (j : I i) (a : C(PAMTorus L, ℂ)) := T i (LF₀ i j.1.1 a)
  let RF (i : V) (j : I i) (a : C(PAMTorus L, ℂ)) := T i (RF₀ i j.1.2 a)
  let cL (i : V) (j : I i) :=
    ‖T i‖ * uvReverseVertexCoefficient_normConstant (K := K i) volume (l i) (G i) (-Q i) (M i) j.1.1
  have hcL (i : V) (j : I i) : 0 ≤ cL i j :=
    mul_nonneg (norm_nonneg _) (uvReverseVertexCoefficient_normConstant_nonneg volume (l i) (G i) (-Q i) (M i) j.1.1)
  have hLc (i : V) (j : I i) : Continuous (LF i j) :=
    (T i).continuous.comp
      (uvReverseVertexCoefficient_continuous_in_potential volume (hKI i) (l i) (G i) (-Q i) (M i) j.1.1)
  have hLb (i : V) (j : I i) (a : C(PAMTorus L, ℂ)) (z : PAMTorus L) :
      ‖LF i j a z‖ ≤ cL i j * (1 + ‖a‖) ^ (M i + 1) := by
    calc
      _ ≤ ‖LF i j a‖ := (LF i j a).norm_coe_le_norm z
      _ ≤ ‖T i‖ * ‖LF₀ i j.1.1 a‖ := (T i).le_opNorm _
      _ ≤ _ := by
        simpa only [cL, mul_assoc] using mul_le_mul_of_nonneg_left
          (uvReverseVertexCoefficient_norm_le volume (hKI i) a (l i) (G i) (-Q i) (M i) j.1.1) (norm_nonneg (T i))
  let K₀ (i : V) := angledConvolutionPath4 L (hu i) (huRe i) (m i) s
  let H₀ (i : V) := angledConvolutionConnector4 L (hu i) (huRe i) (m i) s
  have hRightCoeff (i : V) := uvBoundedVertexCoefficient_local_envelope (T := PAMTorus L)
    (G i) (Q i) (M i) (s := (0 : ℝ)) (ε := (1 : ℝ)) (fun _ ↦ K₀ i) (fun _ ↦ H₀ i)
    (le_add_of_nonneg_left (norm_nonneg (K₀ i))) (le_add_of_nonneg_left (norm_nonneg (H₀ i)))
    (fun _ _ ↦ le_add_of_nonneg_right zero_le_one) (fun _ _ ↦ le_add_of_nonneg_right zero_le_one)
  choose cR hcR dR hRightBound using fun i ↦ (hRightCoeff i).2
  have hRc (i : V) (j : I i) : Continuous (RF i j) :=
    (T i).continuous.comp
      ((ContinuousLinearMap.apply ℂ C(PAMTorus L, ℂ) (f i)).continuous.comp ((hRightCoeff i).1 0 j.1.2).1)
  let cRight (i : V) := ‖T i‖ * (cR i * ‖f i‖)
  have hcRight (i : V) : 0 ≤ cRight i :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (zero_le_one.trans (hcR i)) (norm_nonneg _))
  have hRb (i : V) (j : I i) (a : C(PAMTorus L, ℂ)) (z : PAMTorus L) :
      ‖RF i j a z‖ ≤ cRight i * (1 + ‖a‖) ^ dR i := by
    have hdeg := Finset.mem_antidiagonal.mp j.2
    have hj : j.1.2 ≤ M i := (by omega : j.1.2 ≤ n i).trans (hn i)
    calc
      _ ≤ ‖RF i j a‖ := (RF i j a).norm_coe_le_norm z
      _ ≤ ‖T i‖ * ‖RF₀ i j.1.2 a‖ := (T i).le_opNorm _
      _ ≤ ‖T i‖ * (‖(W i a).coeff j.1.2‖ * ‖f i‖) :=
        mul_le_mul_of_nonneg_left (((W i a).coeff j.1.2).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖T i‖ * ((cR i * (1 + ‖a‖) ^ dR i) * ‖f i‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((hRightBound i 0 (Metric.mem_ball_self zero_lt_one) a j.1.2 hj).1) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp [cRight]; ring
  let commonLeft (i : V) (j : I i) (q : Zspace × Ω) := LF i j (A q.2) q.1.1
  let commonRight (i : V) (j : I i) (q : Zspace × Ω) := RF i j (A q.2) q.1.2
  have hLeftPair : Measurable (fun q : Zspace × Ω ↦ (q.2, q.1.1)) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hRightPair : Measurable (fun q : Zspace × Ω ↦ (q.2, q.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hLM (i : V) (j : I i) :=
    (continuousSample_joint_measurable (T := PAMTorus L) (A := fun ω ↦ LF i j (A ω))
      ((hLc i j).comp_stronglyMeasurable hA)).comp hLeftPair
  have hRM (i : V) (j : I i) :=
    (continuousSample_joint_measurable (T := PAMTorus L) (A := fun ω ↦ RF i j (A ω))
      ((hRc i j).comp_stronglyMeasurable hA)).comp hRightPair
  have hLeftB (i : V) (j : I i) (q : Zspace × Ω) : ‖commonLeft i j q‖ ≤ cL i j * B q.2 ^ (M i + 1) :=
    (hLb i j (A q.2) q.1.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hB₀ q.2) _) (hcL i j))
  have hRightB (i : V) (j : I i) (q : Zspace × Ω) : ‖commonRight i j q‖ ≤ cRight i * B q.2 ^ dR i :=
    (hRb i j (A q.2) q.1.2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hB₀ q.2) _) (hcRight i))
  have hSectionL (i : V) (j : I i) (z : Zspace) : Measurable (fun ω : Ω ↦ commonLeft i j (z, ω)) :=
    (((ContinuousMap.evalCLM ℂ z.1).continuous.comp (hLc i j)).comp_stronglyMeasurable hA).measurable
  have hSectionR (i : V) (j : I i) (z : Zspace) : Measurable (fun ω : Ω ↦ commonRight i j (z, ω)) :=
    (((ContinuousMap.evalCLM ℂ z.2).continuous.comp (hRc i j)).comp_stronglyMeasurable hA).measurable
  have hMeasF (i : V) (j : I i) (z : Zspace) : Measurable (F i j z) := by
    change Measurable (fun ω : Ω ↦ commonLeft i j (z, ω) * H i (z.1 - z.2))
    have hConst : Measurable (fun _ : Ω ↦ H i (z.1 - z.2)) := measurable_const
    exact (hSectionL i j z).mul hConst
  let left (i : V) (j : I i) (z : Zspace) : momentEnvelopeAlgebra B hB :=
    ⟨F i j z, hMeasF i j z,
      cL i j * ‖H i (z.1 - z.2)‖, mul_nonneg (hcL i j) (norm_nonneg _), M i + 1, fun ω ↦ by
        change ‖commonLeft i j (z, ω) * H i (z.1 - z.2)‖ ≤ _
        calc
          _ = ‖commonLeft i j (z, ω)‖ * ‖H i (z.1 - z.2)‖ := norm_mul _ _
          _ ≤ (cL i j * B ω ^ (M i + 1)) * ‖H i (z.1 - z.2)‖ :=
            mul_le_mul_of_nonneg_right (hLeftB i j (z, ω)) (norm_nonneg _)
          _ = _ := mul_right_comm _ _ _⟩
  let right (i : V) (j : I i) (z : Zspace) : momentEnvelopeAlgebra B hB :=
    ⟨G₁ i j z, hSectionR i j z, cRight i, hcRight i, dR i,
      fun ω ↦ hRightB i j (z, ω)⟩
  have hFubini (i : V) (q : momentEnvelopeAlgebra B hB) :
      Integrable (fun z : Zspace × Ω ↦ q.1 z.2 * ∑ j : I i, (left i j z.1).1 z.2 * (right i j z.1).1 z.2)
        (ν.prod P) := by
    change Integrable (fun z : Zspace × Ω ↦ q.1 z.2 * ∑ j : I i,
      (commonLeft i j z * H i (z.1.1 - z.1.2)) * commonRight i j z) (ν.prod P)
    simp only [Finset.mul_sum]
    refine integrable_finset_sum _ (fun j _ ↦ ?_)
    have hDiffM : Measurable (fun z : Zspace ↦ z.1 - z.2) := measurable_fst.sub measurable_snd
    have hKernelM := (hHM i).comp hDiffM
    have hKernelI : Integrable (fun z : Zspace ↦ H i (z.1 - z.2)) ν := by
      simpa only [ContinuousMap.one_apply, one_mul, mul_one] using
        uvEndpointConnector_integrable volume (hHM i) (hHI i) (1 : C(PAMTorus L, ℂ)) 1
    exact momentEnvelope_weighted_connector_integrable hPow hKernelM hKernelI (hLM i j) (hRM i j)
      (hcL i j) (hLeftB i j) (hRightB i j) q
  have hSplit (i : V) (ω : Ω) :
      Y i s ω = ∫ z : Zspace, ∑ j : I i, (left i j z).1 ω * (right i j z).1 ω ∂ν := by
    have hp := angledSmoothedVertexCoefficient_hasDerivAt_split L (hu i) (huRe i) (m i) (M := M i) (n := n i)
      (by have := hn i; omega) (A ω) (hG i) (hQ i) (J i) (f i) (hJI i) (x i) hs
    have hEq := (hd ω s (Metric.mem_ball_self hε) i).unique hp
    rw [integral_finset_sum]
    · let g (j : ℕ × ℕ) := ∫ z : Zspace,
        T i (LF₀ i j.1 (A ω)) z.1 * H i (z.1 - z.2) * T i (RF₀ i j.2 (A ω)) z.2 ∂ν
      have hSum : (∑ j : I i, g j.1) = ∑ j ∈ antidiagonal (n i), g j := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach _ _
      change Y i s ω = ∑ j : I i, g j.1
      exact hEq.trans ((Finset.sum_congr rfl fun j _ ↦ hPair i (LF₀ i j.1 (A ω)) (RF₀ i j.2 (A ω))).trans
        hSum.symm)
    · intro j _
      exact uvEndpointConnector_integrable volume (hHM i) (hHI i) (LF i j (A ω)) (RF i j (A ω))
  let Z (i : V) : momentEnvelopeAlgebra B hB :=
    ⟨X i s, hX i s, 1, zero_le_one, 1, fun ω ↦ by
      simpa only [one_mul, pow_one] using (hBounds ω s (Metric.mem_ball_self hε) i).1⟩
  exact ⟨B, hB, hPow, Z, left, right, fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩,
    uvOrderedCumulant_hasDerivAt_connectorSum ν hB hPow X Y hε hX (fun i ↦ hY i s)
      hBounds hd left right hFubini hSplit⟩


end PAM4D
