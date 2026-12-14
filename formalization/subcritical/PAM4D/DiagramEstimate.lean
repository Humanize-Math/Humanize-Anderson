import PAM4D.Ultraviolet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial estimates for a retained ultraviolet tree

Each retained edge carries a chain propagator, an exterior heat kernel, or
a covariance. The unused covariance edges are bounded in supremum norm.
-/

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace PAM4D

section ProductMeasure

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

private theorem diagramCons_measurable {n : ℕ} (x : X) :
    Measurable (fun y : Fin n → X => (Fin.cons (α := fun _ => X) x y)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_const
  · simpa only [Fin.cons_succ] using measurable_pi_apply j

private theorem diagramSnoc_measurable {n : ℕ} :
    Measurable (fun z : (Fin n → X) × X => Fin.snoc (α := fun _ => X) z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using measurable_snd
  · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j).comp measurable_fst

/-- The order of leaf eliminations gives the actual anchored finite Haar
    product integral. This is Tonelli's theorem with the last coordinate
    split off at each step. -/
theorem uvIteratedIntegral_eq_pi {n : ℕ} (f : (Fin (n + 1) → X) → ℝ≥0∞)
    (hf : Measurable f) (x : X) : uvIteratedIntegral μ n f x =
      ∫⁻ y : Fin n → X, f (Fin.cons x y) ∂Measure.pi (fun _ => μ) := by
  induction n with
  | zero =>
    have heq (y : Fin 0 → X) : Fin.cons x y = fun _ => x := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      exact Fin.cons_zero _ _
    simp only [uvIteratedIntegral, heq, lintegral_const, Measure.pi_empty_univ, mul_one]
  | succ n ih =>
    let g : (Fin (n + 1) → X) → ℝ≥0∞ := fun z => ∫⁻ y, f (Fin.snoc z y) ∂μ
    have hg : Measurable g := (hf.comp (diagramSnoc_measurable (n := n + 1) (X := X))).lintegral_prod_right'
    let e : (Fin (n + 1) → X) ≃ᵐ (X × (Fin n → X)) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n)
    have hmp : MeasurePreserving e.symm (μ.prod (Measure.pi (fun _ : Fin n => μ)))
        (Measure.pi (fun _ : Fin (n + 1) => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm
    have he (z : X × (Fin n → X)) : e.symm z = Fin.snoc z.2 z.1 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
    have hF : Measurable (fun q : X × (Fin n → X) => f (Fin.cons x (e.symm q))) :=
      hf.comp ((diagramCons_measurable x).comp e.symm.measurable)
    calc
      _ = ∫⁻ z : Fin n → X, ∫⁻ y, f (Fin.snoc (Fin.cons x z) y) ∂μ ∂Measure.pi (fun _ => μ) :=
        ih g hg
      _ = ∫⁻ z : Fin n → X, ∫⁻ y, f (Fin.cons x (e.symm (y, z))) ∂μ ∂Measure.pi (fun _ => μ) := by
        simp_rw [he, Fin.cons_snoc_eq_snoc_cons]
      _ = ∫⁻ q : X × (Fin n → X), f (Fin.cons x (e.symm q)) ∂μ.prod (Measure.pi (fun _ => μ)) :=
        (lintegral_prod_symm _ hF.aemeasurable).symm
      _ = _ := hmp.lintegral_comp_emb e.symm.measurableEmbedding (fun y => f (Fin.cons x y))

end ProductMeasure

/-- The three kinds of edges retained by the ultraviolet tree. -/
inductive UVDiagramEdge where
  | propagator
  | heat
  | covariance

/-- A retained tree with its anchor first and each later vertex after its
    parent. The label records the actual kernel on the parent edge. -/
inductive UVRetainedTree : ℕ → Type
  | root : UVRetainedTree 0
  | attach {n : ℕ} (tree : UVRetainedTree n) (parent : Fin (n + 1))
      (kind : UVDiagramEdge) : UVRetainedTree (n + 1)

section DiagramKernel

variable {X : Type*} [PseudoMetricSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

/-- The actual complex product of the retained difference kernels. -/
def UVRetainedTree.integrand (J : UVDiagramEdge → X → ℂ) : {n : ℕ} → UVRetainedTree n →
    (Fin (n + 1) → X) → ℂ
  | 0, .root, _ => 1
  | _ + 1, .attach T p k, z =>
    T.integrand J (Fin.init z) * J k (Fin.init z p - z (Fin.last _))

/-- Interpret the retained edge list as the existing rooted integration
    tree by taking the norm of every kernel. -/
noncomputable def UVRetainedTree.absoluteTree (J : UVDiagramEdge → X → ℂ) : {n : ℕ} →
    UVRetainedTree n → UVKernelTree (X := X) n
  | 0, .root => .root
  | _ + 1, .attach T p k => .attach (T.absoluteTree J) p (fun x y => ENNReal.ofReal ‖J k (x - y)‖)

omit [PseudoMetricSpace X] [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem uvRetainedTree_absoluteTree (J : UVDiagramEdge → X → ℂ) {n : ℕ} (T : UVRetainedTree n)
    (z : Fin (n + 1) → X) : (T.absoluteTree J).integrand z = ENNReal.ofReal ‖T.integrand J z‖ := by
  induction T with
  | root => simp [UVRetainedTree.absoluteTree, UVRetainedTree.integrand, UVKernelTree.integrand]
  | @attach n T p k ih =>
    simp only [UVRetainedTree.absoluteTree, UVRetainedTree.integrand, UVKernelTree.integrand, ih,
      norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]

/-- A deterministic UV diagram after the rooted reordering. The additional
    list consists precisely of the covariance factors discarded from the
    spanning tree. -/
def uvDiagramKernelProduct {n q : ℕ} (T : UVRetainedTree n) (J : UVDiagramEdge → X → ℂ)
    (unused : Fin q → Fin (n + 1) × Fin (n + 1)) (z : Fin (n + 1) → X) : ℂ :=
  T.integrand J z * ∏ i : Fin q, J .covariance (z (unused i).1 - z (unused i).2)

/-- Externally fixing one vertex leaves a product measure on all other
    insertion and exterior positions. -/
noncomputable def uvDiagramAnchoredMass {n q : ℕ} (P : ℝ) (T : UVRetainedTree n)
    (J : UVDiagramEdge → X → ℂ) (unused : Fin q → Fin (n + 1) × Fin (n + 1)) (x : X) : ℝ≥0∞ :=
  ∫⁻ y : Fin n → X,
    ENNReal.ofReal ((1 + uvVertexDiameter (Fin.cons x y)) ^ P * ‖uvDiagramKernelProduct T J unused (Fin.cons x y)‖)
      ∂Measure.pi (fun _ => μ)

omit [AddCommGroup X] [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem diagramVertexDiameter_continuous {n : ℕ} :
    Continuous (uvVertexDiameter : (Fin (n + 1) → X) → ℝ) := by
  unfold uvVertexDiameter
  apply Continuous.finset_sup'_apply
  intro p _
  exact (continuous_apply p.1).dist (continuous_apply p.2)

private theorem uvRetainedTree_measurable (J : UVDiagramEdge → X → ℂ) (hJ : ∀ k, Measurable (J k))
    {n : ℕ} (T : UVRetainedTree n) : Measurable (T.integrand J) := by
  induction T with
  | root => exact measurable_const
  | @attach n T p k ih =>
    have hInit : Measurable (Fin.init : (Fin (n + 2) → X) → Fin (n + 1) → X) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc)
    exact (ih.comp hInit).mul ((hJ k).comp (((measurable_pi_apply p).comp hInit).sub
      (measurable_pi_apply (Fin.last (n + 1)))))

private theorem uvDiagramKernelProduct_measurable (J : UVDiagramEdge → X → ℂ) (hJ : ∀ k, Measurable (J k))
    {n q : ℕ} (T : UVRetainedTree n) (unused : Fin q → Fin (n + 1) × Fin (n + 1)) :
    Measurable (uvDiagramKernelProduct T J unused) :=
  (uvRetainedTree_measurable J hJ T).mul (Finset.measurable_prod univ (fun i _ =>
    (hJ .covariance).comp ((measurable_pi_apply (unused i).1).sub (measurable_pi_apply (unused i).2))))

omit [IsTopologicalAddGroup X] [SecondCountableTopology X] [BorelSpace X] in
/-- Bridge the usual real weighted `L¹` estimate to the nonnegative
    measure integral used in the tree bound. -/
theorem uvWeightedEdgeMass_of_integral (P : ℝ) (J : X → ℂ) (C : ℝ≥0)
    (hInt : Integrable (fun y => (1 + dist y 0) ^ P * ‖J y‖) μ)
    (hBound : (∫ y, (1 + dist y 0) ^ P * ‖J y‖ ∂μ) ≤ (C : ℝ)) :
    (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * ENNReal.ofReal ‖J y‖ ∂μ) ≤ (C : ℝ≥0∞) := by
  have hP₀ (y : X) : 0 ≤ (1 + dist y 0) ^ P := by positivity
  simp_rw [← ENNReal.ofReal_mul (hP₀ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ => by positivity)]
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hBound

theorem uvRetainedTree_weightedBounds [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {P : ℝ}
    (hP : 0 ≤ P) (J : UVDiagramEdge → X → ℂ) (hJ : ∀ k, Measurable (J k)) (C : ℝ≥0)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0)
    (hMass : ∀ k, (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * ENNReal.ofReal ‖J k y‖ ∂μ) ≤ (C : ℝ≥0∞))
    {n : ℕ} (T : UVRetainedTree n) : UVKernelTree.Bounds μ ((T.absoluteTree J).weighted P) (C ^ n) := by
  induction T with
  | root => simpa [UVRetainedTree.absoluteTree, UVKernelTree.weighted] using
      (UVKernelTree.Bounds.root (X := X) (μ := μ))
  | @attach n T p k ih =>
    simp only [UVRetainedTree.absoluteTree, UVKernelTree.weighted, pow_succ]
    apply UVKernelTree.Bounds.attach ih
    · intro x
      have hWeight : Continuous (fun y : X => (1 + dist x y) ^ P) :=
        (continuous_const.add (continuous_const.dist continuous_id)).rpow_const (fun _ => Or.inr hP)
      exact (ENNReal.measurable_ofReal.comp hWeight.measurable).mul
        (ENNReal.measurable_ofReal.comp ((hJ k).comp (measurable_const.sub measurable_id)).norm)
    · intro x
      rw [uvHaar_edge_weight_mass μ P (fun z => ENNReal.ofReal ‖J k z‖) hDist]
      exact hMass k

/-- The retained weighted Haar tree bound controls the actual complex
    diagram in the anchored product measure. Each covariance omitted from
    the tree adds just one factor of its supremum bound. -/
theorem uvDiagramAnchoredMass_le [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {P : ℝ} (hP : 0 ≤ P) (J : UVDiagramEdge → X → ℂ) (hJ : ∀ k, Measurable (J k)) (C : ℝ≥0)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0)
    (hMass : ∀ k, (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * ENNReal.ofReal ‖J k y‖ ∂μ) ≤ (C : ℝ≥0∞))
    (hSup : ∀ y, ‖J .covariance y‖ ≤ (C : ℝ)) {n q : ℕ} (T : UVRetainedTree n)
    (unused : Fin q → Fin (n + 1) × Fin (n + 1)) (x : X) :
    uvDiagramAnchoredMass μ P T J unused x ≤ ((C ^ (n + q) : ℝ≥0) : ℝ≥0∞) := by
  let g : (Fin (n + 1) → X) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal ((1 + uvVertexDiameter z) ^ P * ‖uvDiagramKernelProduct T J unused z‖)
  have hW : Continuous (fun z : Fin (n + 1) → X => (1 + uvVertexDiameter z) ^ P) :=
    (continuous_const.add diagramVertexDiameter_continuous).rpow_const (fun _ => Or.inr hP)
  have hG : Measurable g := ENNReal.measurable_ofReal.comp
    (hW.measurable.mul (uvDiagramKernelProduct_measurable J hJ T unused).norm)
  have hT := uvRetainedTree_weightedBounds μ hP J hJ C hDist hMass T
  have hWeighted := uvWeightedTree_diameter_integral μ hP (T.absoluteTree J) hT x
  have hPoint (z : Fin (n + 1) → X) : g z ≤ ((C ^ q : ℝ≥0) : ℝ≥0∞) *
      (ENNReal.ofReal ((1 + uvVertexDiameter z) ^ P) * (T.absoluteTree J).integrand z) := by
    let M : Fin q → ℂ := fun i => J .covariance (z (unused i).1 - z (unused i).2)
    have hNorm (s : Finset (Fin q)) : ‖∏ i ∈ s, M i‖ ≤ (C : ℝ) ^ s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha, card_insert_of_not_mem ha, norm_mul, pow_succ]
        exact (mul_le_mul (hSup _) ih (norm_nonneg _) C.coe_nonneg).trans_eq (mul_comm _ _)
    have hN : ENNReal.ofReal ‖∏ i : Fin q, M i‖ ≤ ((C ^ q : ℝ≥0) : ℝ≥0∞) := by
      have h := ENNReal.ofReal_le_ofReal (hNorm univ)
      simpa only [Finset.card_univ, Fintype.card_fin, ← NNReal.coe_pow,
        ENNReal.ofReal_coe_nnreal] using h
    have hW₀ : 0 ≤ (1 + uvVertexDiameter z) ^ P :=
      Real.rpow_nonneg (by linarith [uvVertexDiameter_nonneg z]) _
    simp only [g, uvDiagramKernelProduct, norm_mul, ENNReal.ofReal_mul hW₀,
      ENNReal.ofReal_mul (norm_nonneg _), uvRetainedTree_absoluteTree]
    change ENNReal.ofReal ((1 + uvVertexDiameter z) ^ P) *
      (ENNReal.ofReal ‖T.integrand J z‖ * ENNReal.ofReal ‖∏ i : Fin q, M i‖) ≤ _
    calc
      _ ≤ ENNReal.ofReal ((1 + uvVertexDiameter z) ^ P) *
          (ENNReal.ofReal ‖T.integrand J z‖ * ((C ^ q : ℝ≥0) : ℝ≥0∞)) := by gcongr
      _ = _ := by ac_rfl
  calc
    _ = uvIteratedIntegral μ n g x := (uvIteratedIntegral_eq_pi μ g hG x).symm
    _ ≤ uvIteratedIntegral μ n (fun z => ((C ^ q : ℝ≥0) : ℝ≥0∞) *
        (ENNReal.ofReal ((1 + uvVertexDiameter z) ^ P) * (T.absoluteTree J).integrand z)) x :=
      uvIteratedIntegral_mono μ hPoint x
    _ ≤ _ := by
      rw [uvIteratedIntegral_const_mul]
      exact (mul_le_mul_left' hWeighted _).trans_eq (by rw [← ENNReal.coe_mul, ← pow_add, add_comm])

/-- In a connected ultraviolet diagram with `b` insertion positions, `k`
    chain slots and `j` pairs, the retained edges and unused covariance
    factors require exactly `b+k+j` uses of the common kernel bound. -/
theorem uvDiagramAnchoredMass_counted [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {P : ℝ} (hP : 0 ≤ P) (J : UVDiagramEdge → X → ℂ) (hJ : ∀ k, Measurable (J k)) (C : ℝ≥0)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0)
    (hMass : ∀ k, (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * ENNReal.ofReal ‖J k y‖ ∂μ) ≤ (C : ℝ≥0∞))
    (hSup : ∀ y, ‖J .covariance y‖ ≤ (C : ℝ)) {n q b k j : ℕ} (T : UVRetainedTree n)
    (unused : Fin q → Fin (n + 1) × Fin (n + 1)) (x : X)
    (hTree : n + 1 = b + 2 * k) (hUnused : q + k = j + 1) :
    uvDiagramAnchoredMass μ P T J unused x ≤ ((C ^ (b + k + j) : ℝ≥0) : ℝ≥0∞) := by
  rw [← show n + q = b + k + j by omega]
  exact uvDiagramAnchoredMass_le μ hP J hJ C hDist hMass hSup T unused x

/-- The anchored mass bound gives Bochner integrability of the actual
    spatial amplitude and the corresponding real weighted `L¹` estimate.
    This is the deterministic integrability needed for space-noise Fubini. -/
theorem uvDiagramAnchored_integrable_of_mass {P : ℝ} (hP : 0 ≤ P)
    (J : UVDiagramEdge → X → ℂ) (hJ : ∀ k, Measurable (J k))
    {n q : ℕ} (T : UVRetainedTree n) (unused : Fin q → Fin (n + 1) × Fin (n + 1))
    (x : X) (C : ℝ≥0) (hMass : uvDiagramAnchoredMass μ P T J unused x ≤ (C : ℝ≥0∞)) :
    Integrable (fun y : Fin n → X => uvDiagramKernelProduct T J unused (Fin.cons x y))
        (Measure.pi (fun _ => μ)) ∧
    (∫ y : Fin n → X,
      (1 + uvVertexDiameter (Fin.cons x y)) ^ P * ‖uvDiagramKernelProduct T J unused (Fin.cons x y)‖
      ∂Measure.pi (fun _ => μ)) ≤ (C : ℝ) := by
  let ν : Measure (Fin n → X) := Measure.pi (fun _ => μ)
  let a : (Fin n → X) → ℂ := fun y => uvDiagramKernelProduct T J unused (Fin.cons x y)
  let w : (Fin n → X) → ℝ := fun y => (1 + uvVertexDiameter (Fin.cons x y)) ^ P
  have ha : Measurable a := (uvDiagramKernelProduct_measurable J hJ T unused).comp
    (diagramCons_measurable x)
  have hw : Measurable w := ((continuous_const.add diagramVertexDiameter_continuous).rpow_const
    (fun _ => Or.inr hP)).measurable.comp (diagramCons_measurable x)
  have hw₁ (y : Fin n → X) : 1 ≤ w y := by
    apply Real.one_le_rpow _ hP
    linarith [uvVertexDiameter_nonneg (Fin.cons x y)]
  have hNonneg (y : Fin n → X) : 0 ≤ w y * ‖a y‖ :=
    mul_nonneg (zero_le_one.trans (hw₁ y)) (norm_nonneg _)
  have hWeightedInt : Integrable (fun y => w y * ‖a y‖) ν := by
    refine ⟨(hw.mul ha.norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_of_nonneg (hNonneg _)]
    exact hMass.trans_lt ENNReal.coe_lt_top
  refine ⟨hWeightedInt.mono' ha.aestronglyMeasurable
    (.of_forall fun y => le_mul_of_one_le_left (norm_nonneg _) (hw₁ y)), ?_⟩
  change (∫ y, w y * ‖a y‖ ∂ν) ≤ (C : ℝ)
  change (∫⁻ y, ENNReal.ofReal (w y * ‖a y‖) ∂ν) ≤ (C : ℝ≥0∞) at hMass
  rw [← ofReal_integral_eq_lintegral_ofReal hWeightedInt (.of_forall hNonneg), ← ENNReal.ofReal_coe_nnreal] at hMass
  exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp hMass

end DiagramKernel

end PAM4D
