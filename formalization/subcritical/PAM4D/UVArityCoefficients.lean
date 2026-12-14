import PAM4D.UVArityWick

open Finset MeasureTheory Polynomial
open scoped BigOperators Polynomial ContinuousMap Classical

noncomputable section

namespace PAM4D

/-- The retained degree-`r` coefficient of the actual smoothed operator vertex. -/
def uvAritySmoothedCoefficient4 {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ)
    (G Q : ℂ[X]) (M r : ℕ) (A f : C(PAMTorus L, ℂ)) (x : PAMTorus L) : ℂ :=
  let action := algebraMap ℂ (Module.End ℂ C(PAMTorus L, ℂ))
  let green := uvConvolution volume (angledHeatPath4 L u m 1) (angledHeatPath4_integrable L hu huRe m 1)
  let heat := uvConvolution volume (fun y => (compactTorusHeat4 L δ y : ℂ)) (uvArityHeat_integrable hδ)
  heat ((finiteVertex (M + 1) (C (uvMultiplication A) * G.map action + (-Q).map action) (C green)).coeff r f) x

/-- The scalar factor of one word, including the cutoff by its minimum possible degree. -/
def uvArityWordCoefficient (G Q : ℂ[X]) (r : ℕ) {M : ℕ} (a : UVWordIndex M) : ℂ :=
  if (uvGaussianPositions a.2).card + 2 * uvBareVertexCount a.1 a.2 ≤ r then
    (G ^ (uvGaussianPositions a.2).card * (-Q) ^ uvBareVertexCount a.1 a.2).coeff r
  else 0

theorem uvAritySmoothedCoefficient4_words {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ)
    {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (M r : ℕ) (A f : C(PAMTorus L, ℂ)) (x : PAMTorus L) :
    uvAritySmoothedCoefficient4 hδ hu huRe m G Q M r A f x =
      ∑ a : UVWordIndex M, uvArityWordCoefficient G Q r a *
        uvAritySmoothedWord4 hδ hu huRe m A f a.1 a.2 x := by
  let H (y : PAMTorus L) := (compactTorusHeat4 L δ y : ℂ)
  let K := angledHeatPath4 L u m 1
  have hKI : Integrable K := angledHeatPath4_integrable L hu huRe m 1
  have hHI : Integrable H := uvArityHeat_integrable hδ
  unfold uvAritySmoothedCoefficient4
  dsimp only
  rw [uvSmoothedVertex_polynomial_coeff _ _ _ _ _ _ _ hG hQ r M x, Fintype.sum_sigma]
  let term (j : ℕ) (w : Fin (j + 1) → Bool) :=
    if (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ r then
      (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount j w).coeff r *
        ∫ y, H y * (uvPathProfile volume K hKI A 1 f j w) (x - y)
    else 0
  change (∑ j ∈ range (M + 1), ∑ w, term j w) = _
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ w, term j w) (M + 1)]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro w hw
  simp only [term, uvArityWordCoefficient, uvAritySmoothedWord4, ite_mul, zero_mul]
  rfl

/-- A fixed enumeration of insertions for Wick's pairing list. -/
def uvInsertionOrder {V : Type} [Fintype V] (ℓ : V → ℕ) : LinearOrder (UVChainInsertion ℓ) :=
  LinearOrder.lift' (Fintype.equivFin (UVChainInsertion ℓ)) (Fintype.equivFin (UVChainInsertion ℓ)).injective

/-- The connected Wick integral with its true dependent insertion spaces and
    physical boundary heat, propagator, and covariance factors. -/
def uvArityConnectedPhysicalWord4 {L : ℝ} [Fact (0 < L)] {V : Type} [Fintype V]
    (u : ℂ) (m : V → ℂ) (δ : ℝ) (x z : V → PAMTorus L) (φ : Coordinates 4 → ℝ)
    (root : V) (ℓ : V → ℕ) (w : ∀ v, Fin (ℓ v + 1) → Bool)
    (ord : LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder ℓ) : ℂ :=
  letI := ord
  ∫ a : ∀ v, Fin (ℓ v + 1) → PAMTorus L,
    (∏ v, uvPhysicalChainHeatAmplitude4 L u (m v) δ (x v) (z v) (ℓ v) (a v)) *
    ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ w)).filter
        (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root v),
      (p.map (fun e => physicalUVCovariance4 L φ (a e.1.1 e.1.2 - a e.2.1 e.2.2))).prod

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type} [Fintype V] {L B : ℝ} [Fact (0 < L)]

noncomputable local instance uvPhysicalCoeffPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance uvPhysicalCoeffBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

/-- Cumulants of arbitrary retained coefficients of the actual smoothed UV
    vertices. The expansion keeps each slot's separate degree, operator
    parameters, boundary points, and true Gaussian insertion positions. -/
theorem uvAritySmoothedCoefficient_cumulant_connected (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (x z : V → PAMTorus L) (f : V → C(PAMTorus L, ℂ))
    (hf : ∀ v a, f v a = (compactTorusHeat4 L δ (z v - a) : ℂ))
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M r : V → ℕ) (root : V)
    (ord : ∀ ℓ : V → ℕ, LinearOrder (UVChainInsertion ℓ) := uvInsertionOrder) :
    uvOrderedCumulant P (fun v ω => uvAritySmoothedCoefficient4 hδ hu huRe (m v)
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v)) =
      ∑ a : ∀ v, UVWordIndex (M v),
        (∏ v, uvArityWordCoefficient (G v) (Q v) (r v) (a v)) *
          uvArityConnectedPhysicalWord4 u m δ x z φ root (fun v => (a v).1) (fun v => (a v).2)
            (ord (fun v => (a v).1)) := by
  let J (v : V) := UVWordIndex (M v)
  letI (v : V) : Inhabited (J v) := ⟨⟨0, fun _ => false⟩⟩
  let c (v : V) (a : J v) := uvArityWordCoefficient (G v) (Q v) (r v) a
  let Y (v : V) (a : J v) (ω : Ω) :=
    uvAritySmoothedWord4 hδ hu huRe (m v) (A ω) (f v) a.1 a.2 (x v)
  let X (v : V) (a : J v) (ω : Ω) := c v a * Y v a ω
  have hExpand (v : V) (ω : Ω) : uvAritySmoothedCoefficient4 hδ hu huRe (m v)
      (G v) (Q v) (M v) (r v) (A ω) (f v) (x v) = ∑ a : J v, X v a ω :=
    uvAritySmoothedCoefficient4_words hδ hu huRe (m v) (hG v) (hQ v) (M v) (r v) (A ω) (f v) (x v)
  simp_rw [hExpand]
  have hWick (a : ∀ v, J v) :
      (∀ (p : Setoid V) (b : Quotient p), Integrable (fun ω => ∏ v : UVDependentBlock p b, Y v.1 (a v.1) ω) P) ∧
      uvOrderedCumulant P (fun v ω => Y v (a v) ω) =
        uvArityConnectedPhysicalWord4 u m δ x z φ root (fun v => (a v).1) (fun v => (a v).2)
          (ord (fun v => (a v).1)) := by
    letI := ord (fun v => ((a v).1 : ℕ))
    exact uvAritySmoothedWord_cumulant_connected hL W hφ hc hφM hB ξ hξ hVersion A hA
      hu huRe m hδ x z f hf (fun v => (a v).1) (fun v => (a v).2) root
  have hI (a : ∀ v, J v) (p : Setoid V) (b : Quotient p) :
      Integrable (fun ω => ∏ v : UVDependentBlock p b, X v.1 (a v.1) ω) P := by
    apply (((hWick a).1 p b).const_mul (∏ v : UVDependentBlock p b, c v.1 (a v.1))).congr
    exact .of_forall fun ω => (prod_mul_distrib (f := fun v : UVDependentBlock p b => c v.1 (a v.1))
      (g := fun v => Y v.1 (a v.1) ω)).symm
  rw [uvOrderedCumulant_sum_choices X hI]
  apply sum_congr rfl
  intro a ha
  change uvOrderedCumulant P (fun v ω => c v (a v) * Y v (a v) ω) = _
  rw [uvOrderedCumulant_mul_slots (fun v => c v (a v)) (fun v ω => Y v (a v) ω), (hWick a).2]

end PAM4D
