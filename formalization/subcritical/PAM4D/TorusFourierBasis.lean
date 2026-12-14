import PAM4D.TorusOperatorKernel

/-!
# Fourier basis for the physical torus

Completeness follows from separation of points by the first coordinate
characters and density of continuous maps in the physical Haar space.
-/

open AddCircle Filter Function MeasureTheory Set Submodule
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- The unnormalized Fourier character as a continuous function. -/
def torusFourierMonomial (k : Grid 4) : C(PAMTorus L, ℂ) where
  toFun x := ∏ d, fourier (k d) (x d)
  continuous_toFun := continuous_finset_prod _ (fun d _ ↦
    (fourier (k d)).continuous.comp (continuous_apply d))

omit [Fact (0 < L)] in
theorem torusFourierMonomial_zero : torusFourierMonomial (L := L) 0 = 1 := by
  ext x
  simp [torusFourierMonomial, fourier_zero]

omit [Fact (0 < L)] in
theorem torusFourierMonomial_add (k l : Grid 4) :
    torusFourierMonomial (L := L) (k + l) = torusFourierMonomial k * torusFourierMonomial l := by
  ext x
  simp [torusFourierMonomial, fourier_add, Finset.prod_mul_distrib]

omit [Fact (0 < L)] in
theorem torusFourierMonomial_neg (k : Grid 4) :
    torusFourierMonomial (L := L) (-k) = star (torusFourierMonomial k) := by
  ext x
  simp [torusFourierMonomial, fourier_neg, map_prod]

private def torusFourierStarAlgebra (L : ℝ) [Fact (0 < L)] : StarSubalgebra ℂ C(PAMTorus L, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range torusFourierMonomial)
  star_mem' := by
    show Algebra.adjoin ℂ (range (torusFourierMonomial (L := L))) ≤
      star (Algebra.adjoin ℂ (range (torusFourierMonomial (L := L))))
    refine Algebra.adjoin_le ?_
    rintro - ⟨k, rfl⟩
    exact Algebra.subset_adjoin ⟨-k, torusFourierMonomial_neg k⟩

private theorem torusFourierStarAlgebra_span :
    (torusFourierStarAlgebra L).toSubalgebra.toSubmodule =
      span ℂ (range (torusFourierMonomial (L := L))) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, torusFourierMonomial_zero⟩ ?_ hx
  rintro - - - - ⟨k, rfl⟩ ⟨l, rfl⟩
  exact ⟨k + l, torusFourierMonomial_add k l⟩

private theorem torusFourierStarAlgebra_sep : (torusFourierStarAlgebra L).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨d, hd⟩ := not_forall.mp (fun h : ∀ d : Fin 4, x d = y d ↦ hxy (funext h))
  let k : Grid 4 := fun j ↦ if j = d then 1 else 0
  refine ⟨_, ⟨torusFourierMonomial k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
  have hval (a : PAMTorus L) : torusFourierMonomial k a = fourier 1 (a d) := by
    change (∏ j, fourier (k j) (a j)) = _
    rw [Finset.prod_eq_single_of_mem d (Finset.mem_univ _)]
    · simp [k]
    · intro j _ hj
      simp [k, hj, fourier_zero]
  dsimp only
  rw [hval, hval, fourier_one, fourier_one]
  exact fun h ↦ hd (injective_toCircle (Fact.out : 0 < L).ne' (Subtype.coe_injective h))

theorem torusFourierMonomial_dense :
    (span ℂ (range (torusFourierMonomial (L := L)))).topologicalClosure = ⊤ := by
  rw [← torusFourierStarAlgebra_span]
  exact congrArg (fun A : StarSubalgebra ℂ C(PAMTorus L, ℂ) ↦ A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      torusFourierStarAlgebra_sep)

theorem torusOperatorMode_toLp (k : Grid 4) :
    ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (PAMTorus L)) ℂ (torusFourierMonomial k) =
      ((L ^ 2 : ℝ) : ℂ) • torusOperatorMode L k := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
      (volume : Measure (PAMTorus L)) (torusFourierMonomial k),
    torusOperatorMode_coe k, Lp.coeFn_smul ((L ^ 2 : ℝ) : ℂ) (torusOperatorMode L k)] with x h₁ h₂ h₃
  rw [h₁, h₃]
  change _ = ((L ^ 2 : ℝ) : ℂ) * torusOperatorMode L k x
  rw [h₂, torusOperatorModeFn, ← mul_assoc, ← Complex.ofReal_mul,
    ← mul_pow, mul_inv_cancel₀ (Fact.out : 0 < L).ne', one_pow, Complex.ofReal_one, one_mul]
  rfl

theorem torusOperatorMode_span_dense :
    (span ℂ (range (torusOperatorMode L))).topologicalClosure = ⊤ := by
  have hDense := (ContinuousMap.toLp_denseRange ℂ (volume : Measure (PAMTorus L)) ℂ
    (p := 2) (by norm_num)).topologicalClosure_map_submodule (torusFourierMonomial_dense (L := L))
  rw [map_span] at hDense
  apply top_unique
  rw [← hDense]
  apply Submodule.topologicalClosure_mono
  apply span_le.mpr
  rintro x ⟨y, ⟨k, rfl⟩, rfl⟩
  change ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (PAMTorus L)) ℂ (torusFourierMonomial k) ∈ _
  rw [torusOperatorMode_toLp]
  exact Submodule.smul_mem _ _ (subset_span (mem_range_self k))

/-- Orthonormal basis of physical Fourier modes for the four-dimensional torus. -/
def torusOperatorFourierBasis (L : ℝ) [Fact (0 < L)] : HilbertBasis (Grid 4) ℂ (PhysicalTorusL2 L) :=
  HilbertBasis.mk (torusOperatorMode_orthonormal L) torusOperatorMode_span_dense.ge

@[simp] theorem torusOperatorFourierBasis_apply (k : Grid 4) :
    torusOperatorFourierBasis L k = torusOperatorMode L k := by
  rw [torusOperatorFourierBasis, HilbertBasis.coe_mk]

theorem torusOperatorFourierBasis_parseval (F : PhysicalTorusL2 L) :
    (∑' k : Grid 4, ENNReal.ofReal (‖⟪torusOperatorMode L k, F⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (‖F‖ ^ 2) := by
  let e := torusOperatorFourierBasis L
  have hr (k : Grid 4) : e.repr F k = ⟪torusOperatorMode L k, F⟫_ℂ := by
    rw [HilbertBasis.repr_apply_apply]
    simp [e]
  have hs : ∑' k : Grid 4, ‖e.repr F k‖ ^ 2 = ‖F‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr F)
    simpa [Real.rpow_two, e.repr.norm_map] using hn.symm
  rw [← hs, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)]
  · simp_rw [hr]
  · simpa only [hr, e, torusOperatorFourierBasis_apply] using e.orthonormal.inner_products_summable F

/-- Squared operator norm is bounded by the summed Fourier matrix energy. -/
theorem torusOperator_norm_sq_le_fourier_energy (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)
    {E : ℝ} (hE : 0 ≤ E)
    (hEnergy : (∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2)) ≤
      ENNReal.ofReal E) : ‖J‖ ^ 2 ≤ E := by
  let e := torusOperatorFourierBasis L
  have hColumns : (∑' l : Grid 4, ENNReal.ofReal (‖J (torusOperatorMode L l)‖ ^ 2)) ≤ ENNReal.ofReal E := by
    calc
      _ = ∑' l : Grid 4, ∑' k : Grid 4, ENNReal.ofReal (‖torusOperatorKernelCoeff J k l‖ ^ 2) := by
        simp only [torusOperatorKernelCoeff, torusOperatorFourierBasis_parseval]
      _ = ∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2) := by
        let w (kl : Grid 4 × Grid 4) := ENNReal.ofReal (‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2)
        exact (ENNReal.tsum_prod (f := fun l k ↦ w (k, l))).symm.trans
          ((Equiv.prodComm (Grid 4) (Grid 4)).tsum_eq w)
      _ ≤ _ := hEnergy
  suffices h : ‖J‖ ≤ Real.sqrt E by
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hE)
  apply J.opNorm_le_bound (Real.sqrt_nonneg _)
  intro F
  have hSum := (e.hasSum_repr F).mapL J
  simp only [map_smul, e, torusOperatorFourierBasis_apply] at hSum
  apply le_of_tendsto' ((continuous_norm.tendsto (J F)).comp hSum)
  intro s
  have hF : (∑ k ∈ s, ‖e.repr F k‖ ^ 2) ≤ ‖F‖ ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ← torusOperatorFourierBasis_parseval]
    simp only [e, HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply]
    exact ENNReal.sum_le_tsum s
  have hJ : (∑ k ∈ s, ‖J (torusOperatorMode L k)‖ ^ 2) ≤ E := by
    refine (ENNReal.ofReal_le_ofReal_iff hE).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    exact (ENNReal.sum_le_tsum s).trans hColumns
  calc
    ‖∑ k ∈ s, e.repr F k • J (torusOperatorMode L k)‖ ≤
        ∑ k ∈ s, ‖e.repr F k‖ * ‖J (torusOperatorMode L k)‖ := by
      simpa only [norm_smul] using norm_sum_le s (fun k ↦ e.repr F k • J (torusOperatorMode L k))
    _ ≤ Real.sqrt (∑ k ∈ s, ‖e.repr F k‖ ^ 2) *
        Real.sqrt (∑ k ∈ s, ‖J (torusOperatorMode L k)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (‖F‖ ^ 2) * Real.sqrt E :=
      mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hJ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq (norm_nonneg _), mul_comm]

end PAM4D
