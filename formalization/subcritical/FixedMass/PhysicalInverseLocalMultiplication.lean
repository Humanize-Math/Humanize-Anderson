import FixedMass.PhysicalInverseLocalReality

/-! Bounded measurable multipliers, including the discontinuous screening potentials. -/

open Function MeasureTheory PAM4D Submodule
open scoped ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {a : UnitTorus → ℂ} {M : ℝ}

private theorem product_memLp_of_bounded_ae (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M)
    (u : UnitTorusL2) :
    MemLp (fun x => a x * u x) 2 (volume : Measure UnitTorus) := by
  apply (Lp.memLp u).of_le_mul (c := M) (ha.mul (Lp.aestronglyMeasurable u))
  filter_upwards [hBound] with x hx
  change ‖a x * u x‖ ≤ M * ‖u x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private def boundedMulValue (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M) (u : UnitTorusL2) :
    UnitTorusL2 :=
  (product_memLp_of_bounded_ae ha hBound u).toLp _

private theorem boundedMulValue_coe (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M) (u : UnitTorusL2) :
    ⇑(boundedMulValue ha hBound u) =ᵐ[(volume : Measure UnitTorus)] fun x => a x * u x :=
  MemLp.coeFn_toLp _

private def boundedMulLinear (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M) :
    UnitTorusL2 →ₗ[ℂ] UnitTorusL2 where
  toFun := boundedMulValue ha hBound
  map_add' u v := by
    apply Lp.ext
    filter_upwards [boundedMulValue_coe ha hBound (u + v), boundedMulValue_coe ha hBound u,
      boundedMulValue_coe ha hBound v, Lp.coeFn_add u v,
      Lp.coeFn_add (boundedMulValue ha hBound u) (boundedMulValue ha hBound v)] with x h₁ h₂ h₃ h₄ h₅
    change boundedMulValue ha hBound (u + v) x = (boundedMulValue ha hBound u + boundedMulValue ha hBound v) x
    rw [h₁, h₅, h₄, Pi.add_apply, Pi.add_apply, h₂, h₃, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [boundedMulValue_coe ha hBound (c • u), boundedMulValue_coe ha hBound u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (boundedMulValue ha hBound u)] with x h₁ h₂ h₃ h₄
    change boundedMulValue ha hBound (c • u) x = (c • boundedMulValue ha hBound u) x
    rw [h₁, h₄, h₃, Pi.smul_apply, Pi.smul_apply, h₂, smul_eq_mul, smul_eq_mul]
    ring

/-- Pointwise multiplication by an essentially bounded measurable
function on the common physical Hilbert space. -/
def boundedTorusMultiplication (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M) : UnitTorusOperator :=
  (boundedMulLinear ha hBound).mkContinuous M fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [boundedMulValue_coe ha hBound u, hBound] with x hx hb
    change ‖boundedMulValue ha hBound u x‖ ≤ _
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem boundedTorusMultiplication_coe (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M) (u : UnitTorusL2) :
    ⇑(boundedTorusMultiplication ha hBound u) =ᵐ[(volume : Measure UnitTorus)] fun x => a x * u x :=
  boundedMulValue_coe ha hBound u

theorem boundedTorusMultiplication_eq_continuous (a : C(UnitTorus, ℂ)) :
    boundedTorusMultiplication a.continuous.measurable.aestronglyMeasurable
      (.of_forall fun x => a.norm_coe_le_norm x) = torusMultiplication a := by
  ext u : 1
  apply Lp.ext
  filter_upwards [boundedTorusMultiplication_coe a.continuous.measurable.aestronglyMeasurable
    (.of_forall fun x => a.norm_coe_le_norm x) u, torusMultiplication_coe a u] with x hx hy
  exact hx.trans hy.symm

theorem boundedTorusMultiplication_inner_symmetric
    (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M)
    (hReal : ∀ᵐ x ∂(volume : Measure UnitTorus), conj (a x) = a x) (u v : UnitTorusL2) :
    ⟪boundedTorusMultiplication ha hBound u,v⟫_ℂ = ⟪u,boundedTorusMultiplication ha hBound v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedTorusMultiplication_coe ha hBound u,
    boundedTorusMultiplication_coe ha hBound v, hReal] with x hu hv hxr
  rw [hu, hv, RCLike.inner_apply', RCLike.inner_apply', map_mul, hxr]
  ring

theorem boundedTorusMultiplication_conjugation_commutes
    (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M)
    (hReal : ∀ᵐ x ∂(volume : Measure UnitTorus), conj (a x) = a x) (u : UnitTorusL2) :
    unitTorusL2Conjugation (boundedTorusMultiplication ha hBound u) =
      boundedTorusMultiplication ha hBound (unitTorusL2Conjugation u) := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (boundedTorusMultiplication ha hBound u),
    unitTorusL2Conjugation_coe u, boundedTorusMultiplication_coe ha hBound u,
    boundedTorusMultiplication_coe ha hBound (unitTorusL2Conjugation u),
    hReal] with x hx hu h₁ h₂ hxr
  rw [hx, h₁, h₂, hu, map_mul, hxr]

theorem boundedTorusMultiplication_commutes_continuous
    (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M)
    (χ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
    boundedTorusMultiplication ha hBound (torusMultiplication χ u) =
      torusMultiplication χ (boundedTorusMultiplication ha hBound u) := by
  apply Lp.ext
  filter_upwards [boundedTorusMultiplication_coe ha hBound (torusMultiplication χ u),
    boundedTorusMultiplication_coe ha hBound u, torusMultiplication_coe χ u,
    torusMultiplication_coe χ (boundedTorusMultiplication ha hBound u)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄, h₂]
  ring

/-- The residual identity holds for real bounded measurable potentials
that agree almost everywhere wherever the cutoff is nonzero. -/
theorem localizedDomainInverse_residual_eq_ae
    (m : ℝ) {a' : UnitTorus → ℂ} {M' : ℝ}
    (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M)
    (ha' : AEStronglyMeasurable a' (volume : Measure UnitTorus))
    (hBound' : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a' x‖ ≤ M')
    (χ : C(UnitTorus, ℂ)) (hAgree : ∀ᵐ x ∂(volume : Measure UnitTorus), χ x ≠ 0 → a' x = a x)
    {u v : UnitTorusDomain} (hCut : (v : UnitTorusL2) = torusMultiplication χ (u : UnitTorusL2))
    {f : UnitTorusL2} (hSource : boundedPerturbedDomainOperator m (boundedTorusMultiplication ha hBound) u = f) :
    f - boundedPerturbedDomainOperator m (boundedTorusMultiplication ha' hBound') v =
      (f - torusMultiplication χ f) -
        (bareDomainOperator m v - torusMultiplication χ (bareDomainOperator m u)) := by
  have hMul :
      boundedTorusMultiplication ha' hBound' (v : UnitTorusL2) =
        torusMultiplication χ (boundedTorusMultiplication ha hBound (u : UnitTorusL2)) := by
    rw [hCut]
    apply Lp.ext
    filter_upwards [boundedTorusMultiplication_coe ha' hBound' (torusMultiplication χ (u : UnitTorusL2)),
      boundedTorusMultiplication_coe ha hBound (u : UnitTorusL2),
      torusMultiplication_coe χ (u : UnitTorusL2),
      torusMultiplication_coe χ (boundedTorusMultiplication ha hBound (u : UnitTorusL2)),
      hAgree] with x h₁ h₂ h₃ h₄ h
    rw [h₁, h₃, h₄, h₂]
    by_cases hχ : χ x = 0
    · rw [hχ, zero_mul, zero_mul, mul_zero]
    · rw [h hχ]
      ring
  rw [boundedPerturbedDomainOperator_apply, hMul, ← hSource,
    boundedPerturbedDomainOperator_apply, map_add]
  abel

/-- The imaginary shifted inverse exists for a real bounded measurable
potential, in particular when screening modifies the potential by indicators. -/
theorem isDomainInverse_boundedMultiplication_localDamped
    (m : ℝ) (hm : 0 < m) (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M)
    (hReal : ∀ᵐ x ∂(volume : Measure UnitTorus), conj (a x) = a x)
    (d : C(UnitTorus, ℝ)) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) :
    let V := boundedTorusMultiplication ha hBound - Complex.I • localDamping σ η (dampingSquareRoot d)
    IsDomainInverse (boundedPerturbedDomainOperator m V) (boundedPerturbedDomainInverse m hm V) :=
  isDomainInverse_localDamped m hm (boundedTorusMultiplication ha hBound) (dampingSquareRoot d)
    (boundedTorusMultiplication_inner_symmetric ha hBound hReal)
    (dampingSquareRoot_inner_symmetric d) hσ hη

end FixedMass
