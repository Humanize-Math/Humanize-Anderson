import Critical.TransitArcScalarHolder

noncomputable section
namespace Critical.Tangent.Cubic.Ordered.Mixed
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Classical
set_option maxHeartbeats 370000

/-- Mixed exponents survive restriction to any block in a partition. -/
theorem Admissible.restrict {V I : Type*} [Fintype V] [Fintype I] {k : V → ℕ}
    (h : Admissible k) {f : I → V} (hf : Injective f) : Admissible (fun i => k (f i)) := by
  refine ⟨fun i => h.pos _,le_trans ?_ h.sum⟩
  rw [← Finset.sum_image (s:=Finset.univ) (f:=fun i => (k i : ℝ)⁻¹) hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

theorem integrable
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : I → Ω → ℂ)
    {k : I → ℕ} (h : Admissible k)
    (hLp : ∀ i, MemLp (X i) (k i) P) : Integrable (fun ω ↦ ∏ i, X i ω) P := by
  have hX (i : I) := (hLp i).aestronglyMeasurable
  refine ⟨(Finset.aestronglyMeasurable_prod _ fun i _ ↦ hX i),
    hasFiniteIntegral_iff_enorm.mpr ((mixed h X hX).trans_lt ?_)⟩
  exact ENNReal.prod_lt_top (fun i _ ↦ (hLp i).eLpNorm_lt_top)

noncomputable local instance cumulantIndependentSplitFintypeSetoid {V : Type*} [Fintype V] :
    Fintype (Setoid V) := diagramPartitionsFintype V
noncomputable local instance cumulantIndependentSplitFintypeQuotient {V : Type*} [Fintype V] (p : Setoid V) :
    Fintype (Quotient p) := Fintype.ofFinite _

/-- A cumulant is bounded by the product of the Lᵏ norms of its slots,
times the absolute partition coefficients. -/
theorem estimate
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : V → ℕ} (hk : Admissible k) (X : V → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (B : V → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hLp : ∀ i, eLpNorm (X i) (k i) P ≤ ENNReal.ofReal (B i)) :
    ‖uvOrderedCumulant P X‖ ≤ cumulantWeightSum V * ∏ i, B i := by
  have hBlock (p : Setoid V) (b : Quotient p) :
      ‖∫ ω, ∏ i : UVDependentBlock p b, X i.1 ω ∂P‖ ≤ ∏ i : UVDependentBlock p b, B i.1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ ↦ hB i.1)).mp
    rw [ofReal_norm_eq_enorm, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hB i.1)]
    refine (enorm_integral_le_lintegral_enorm _).trans ((mixed
      (hk.restrict Subtype.val_injective)
      (fun i : UVDependentBlock p b ↦ X i.1) (fun i ↦ (hX i.1).aestronglyMeasurable)).trans ?_)
    exact Finset.prod_le_prod' fun i _ ↦ hLp i.1
  have hProd (p : Setoid V) : (∏ b : Quotient p, ∏ i : UVDependentBlock p b, B i.1) = ∏ i, B i :=
    (Fintype.prod_sigma (fun j : Sigma (UVDependentBlock p) ↦ B j.2.1)).symm.trans
      ((Equiv.sigmaFiberEquiv (Quotient.mk p)).prod_comp B)
  unfold uvOrderedCumulant cumulantWeightSum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul, norm_prod, ← hProd p]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun b _ ↦ hBlock p b))
    (norm_nonneg _)

end Critical.Tangent.Cubic.Ordered.Mixed
