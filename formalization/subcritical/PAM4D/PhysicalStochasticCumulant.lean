import PAM4D.PhysicalVertexMoments
import PAM4D.StochasticConnectorHierarchy

/-!
# Stochastic derivative of the actual smoothed physical vertex cumulant
-/

open Finset Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)

/-- A sample of a retained angled vertex coefficient, tested at the two
exterior profiles. -/
def uvAngledTestedVertexPath (m : ℂ) (G Q : ℂ[X]) (M n : ℕ)
    (J : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (f : C(PAMTorus L, ℂ)) (x : PAMTorus L)
    (t : ℝ) (A : C(PAMTorus L, ℂ)) : ℂ :=
  let V := finiteVertex (M + 1) (uvBoundedPotential A G Q) (C (angledConvolutionPath4 L hu huRe m t))
  J (V.coeff n f) x

/-- The quadratic coefficient source with the same exterior tests. -/
def uvAngledTestedVertexTangent (m : ℂ) (G Q : ℂ[X]) (M n : ℕ)
    (J : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (f : C(PAMTorus L, ℂ)) (x : PAMTorus L)
    (t : ℝ) (A : C(PAMTorus L, ℂ)) : ℂ :=
  let V := finiteVertex (M + 1) (uvBoundedPotential A G Q) (C (angledConvolutionPath4 L hu huRe m t))
  J ((V * C (angledConvolutionConnector4 L hu huRe m t) * V).coeff n f) x

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}

set_option maxHeartbeats 500000 in
/-- A single moment envelope controls finitely many physical test paths
and their tangents throughout a common positive-time neighborhood. -/
theorem uvAngledTestedVertex_sample_control (m : V → ℂ) {G Q : V → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (J : V → C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (f : V → C(PAMTorus L, ℂ)) (x : V → PAMTorus L)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s) :
    let X (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexPath L hu huRe (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) t (A ω)
    let Y (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexTangent L hu huRe (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) t (A ω)
    ∃ (ε : ℝ) (B : Ω → ℝ), 0 < ε ∧ (∀ ω, 1 + ‖A ω‖ ≤ B ω) ∧
      (∀ d : ℕ, Integrable (fun ω ↦ B ω ^ d) P) ∧
      (∀ i t, Measurable (X i t)) ∧ (∀ i t, Measurable (Y i t)) ∧
      (∀ ω t, t ∈ Metric.ball s ε → ∀ i, ‖X i t ω‖ ≤ B ω ∧ ‖Y i t ω‖ ≤ B ω) ∧
      (∀ ω t, t ∈ Metric.ball s ε → ∀ i, HasDerivAt (fun r ↦ X i r ω) (Y i t ω) t) := by
  intro X Y
  let K (i : V) := angledConvolutionPath4 L hu huRe (m i)
  let H (i : V) := angledConvolutionConnector4 L hu huRe (m i)
  let k (i : V) := ‖K i s‖ + 1
  let h (i : V) := ‖H i s‖ + 1
  have hLoc (i : V) : ∀ᶠ t in 𝓝 s, ‖K i t‖ ≤ k i ∧ ‖H i t‖ ≤ h i := by
    have hKd := angledConvolutionPath4_hasDerivAt L hu huRe (m i) hs
    have hK := HasDerivAt.continuousAt
      (f := angledConvolutionPath4 L hu huRe (m i))
      (f' := angledConvolutionConnector4 L hu huRe (m i) s) (x := s) hKd
    have hH := angledConvolutionConnector4_continuousAt L hu huRe (m i) hs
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
    exact angledSmoothedVertexCoefficient_hasDerivAt L hu huRe (m i) (by have := hn i; omega)
      (A ω) (hG i) (hQ i) (J i) (f i) (x i) (hNb ht).1

/-- Exact stochastic derivative of the smoothed physical coefficient
cumulant. The sample law is used directly, with its polynomial moments. -/
theorem uvAngledTestedVertexCumulant_hasDerivAt
    (m : V → ℂ) {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (J : V → C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (f : V → C(PAMTorus L, ℂ)) (x : V → PAMTorus L)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s) :
    let X (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexPath L hu huRe (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) t (A ω)
    let Y (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexTangent L hu huRe (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) t (A ω)
    HasDerivAt (fun t ↦ uvOrderedCumulant P (fun i ↦ X i t))
      (∑ i, uvOrderedCumulant P (update (fun j ↦ X j s) i (Y i s))) s := by
  intro X Y
  obtain ⟨ε, B, hε, _, hPow, hX, hY, hBounds, hd⟩ :=
    uvAngledTestedVertex_sample_control L hu huRe m hG hQ M n hn J f x A hA hMom hs
  exact uvOrderedCumulant_hasDerivAt_dominated X Y hε hPow hX (fun i ↦ hY i s) hBounds hd

end PAM4D
