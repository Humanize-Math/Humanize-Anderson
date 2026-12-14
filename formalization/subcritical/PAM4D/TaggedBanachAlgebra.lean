import PAM4D.TaggedCoefficients
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.RingTheory.Ideal.Quotient.Operations

open Finset
open scoped BigOperators ENNReal Classical

noncomputable section

namespace PAM4D

abbrev TagPolynomial := MvPolynomial (Fin 2) ℂ

private theorem taggedTruncate_eq_zero (M : ℕ) {p : TagPolynomial}
    (h : ∀ d ∈ covarianceDegrees M, MvPolynomial.coeff (covarianceTag d) p = 0) :
    taggedTruncate M p = 0 := by
  unfold taggedTruncate taggedArrayPoly
  apply sum_eq_zero
  intro d hd
  change MvPolynomial.monomial (covarianceTag d) (MvPolynomial.coeff (covarianceTag d) p) = 0
  rw [h d hd, MvPolynomial.monomial_zero]

/-- The ideal of polynomials whose retained total-degree coefficients vanish. -/
def discardedTaggedIdeal (M : ℕ) : Ideal TagPolynomial where
  carrier := {p | ∀ d ∈ covarianceDegrees M, MvPolynomial.coeff (covarianceTag d) p = 0}
  zero_mem' := fun d _ => MvPolynomial.coeff_zero _
  add_mem' {p q} hp hq := fun d hd => by
    rw [MvPolynomial.coeff_add, hp d hd, hq d hd, add_zero]
  smul_mem' r p hp := fun d hd => by
    change MvPolynomial.coeff (covarianceTag d) (r * p) = 0
    rw [← coeff_taggedTruncate_mul r p hd, taggedTruncate_eq_zero M hp, mul_zero, MvPolynomial.coeff_zero]

@[simp] theorem mem_discardedTaggedIdeal {M : ℕ} (p : TagPolynomial) :
    p ∈ discardedTaggedIdeal M ↔
      ∀ d ∈ covarianceDegrees M, MvPolynomial.coeff (covarianceTag d) p = 0 := Iff.rfl

/-- The finite two-variable algebra retaining all monomials of total degree at most `M`. -/
abbrev TaggedL1Algebra (M : ℕ) := TagPolynomial ⧸ discardedTaggedIdeal M

abbrev TaggedL1Coefficients (M : ℕ) :=
  PiLp (1 : ℝ≥0∞) (fun _ : ↥(covarianceDegrees M) => ℂ)

/-- The operator-independent truncation map, with multiplication inherited from polynomials. -/
def taggedL1Mk (M : ℕ) : TagPolynomial →+* TaggedL1Algebra M :=
  Ideal.Quotient.mk (discardedTaggedIdeal M)

private def retainedCoefficientsOnPolynomials (M : ℕ) : TagPolynomial →+ TaggedL1Coefficients M where
  toFun p := fun d => MvPolynomial.coeff (covarianceTag d.1) p
  map_zero' := by
    ext d
    exact MvPolynomial.coeff_zero _
  map_add' p q := by
    ext d
    exact MvPolynomial.coeff_add _ _ _

/-- The retained coefficients of an element of the quotient. -/
def taggedL1Coefficients (M : ℕ) : TaggedL1Algebra M →+ TaggedL1Coefficients M :=
  QuotientAddGroup.lift (discardedTaggedIdeal M).toAddSubgroup (retainedCoefficientsOnPolynomials M)
    (fun p hp => by
      ext d
      exact (mem_discardedTaggedIdeal p).mp hp d.1 d.2)

@[simp] theorem taggedL1Coefficients_mk (M : ℕ) (p : TagPolynomial) (d : ↥(covarianceDegrees M)) :
    taggedL1Coefficients M (taggedL1Mk M p) d = MvPolynomial.coeff (covarianceTag d.1) p := rfl

theorem taggedL1Mk_surjective (M : ℕ) : Function.Surjective (taggedL1Mk M) :=
  Ideal.Quotient.mk_surjective

theorem taggedL1Mk_eq_mk {M : ℕ} (p q : TagPolynomial) :
    taggedL1Mk M p = taggedL1Mk M q ↔ ∀ d ∈ covarianceDegrees M,
      MvPolynomial.coeff (covarianceTag d) p = MvPolynomial.coeff (covarianceTag d) q := by
  change Ideal.Quotient.mk (discardedTaggedIdeal M) p = Ideal.Quotient.mk (discardedTaggedIdeal M) q ↔ _
  rw [Ideal.Quotient.eq, mem_discardedTaggedIdeal]
  simp only [MvPolynomial.coeff_sub, sub_eq_zero]

@[simp] theorem taggedL1Mk_truncate (M : ℕ) (p : TagPolynomial) :
    taggedL1Mk M (taggedTruncate M p) = taggedL1Mk M p :=
  (taggedL1Mk_eq_mk _ _).mpr fun _ hd => coeff_taggedTruncate p hd

/-- The quotient is identified additively with its finite triangle of retained coefficients. -/
def taggedL1CoefficientsEquiv (M : ℕ) : TaggedL1Algebra M ≃+ TaggedL1Coefficients M :=
  AddEquiv.ofBijective (taggedL1Coefficients M) (by
    constructor
    · intro a b hab
      obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M a
      obtain ⟨q,rfl⟩ := taggedL1Mk_surjective M b
      apply Ideal.Quotient.eq.mpr
      apply (mem_discardedTaggedIdeal (p - q)).mpr
      intro d hd
      rw [MvPolynomial.coeff_sub, sub_eq_zero]
      exact congrArg (fun v : TaggedL1Coefficients M => v ⟨d,hd⟩) hab
    · intro a
      let f (d : ℕ × ℕ) := if h : d ∈ covarianceDegrees M then a ⟨d,h⟩ else 0
      refine ⟨taggedL1Mk M (taggedArrayPoly M f), ?_⟩
      ext d
      rw [taggedL1Coefficients_mk, coeff_taggedArrayPoly _ d.2]
      exact dif_pos d.2)

noncomputable instance taggedL1NormedAddCommGroup (M : ℕ) : NormedAddCommGroup (TaggedL1Algebra M) :=
  NormedAddCommGroup.induced _ _ (taggedL1CoefficientsEquiv M)
    (taggedL1CoefficientsEquiv M).injective

@[simp] theorem norm_taggedL1Mk (M : ℕ) (p : TagPolynomial) :
    ‖taggedL1Mk M p‖ = taggedCovarianceNorm M p := by
  change ‖taggedL1Coefficients M (taggedL1Mk M p)‖ = _
  rw [PiLp.norm_eq_of_L1]
  simp only [taggedL1Coefficients_mk, taggedCovarianceNorm]
  exact sum_attach (covarianceDegrees M) (fun d => ‖MvPolynomial.coeff (covarianceTag d) p‖)

noncomputable instance taggedL1NormedCommRing (M : ℕ) : NormedCommRing (TaggedL1Algebra M) where
  dist_eq := dist_eq_norm
  norm_mul_le a b := by
    obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M a
    obtain ⟨q,rfl⟩ := taggedL1Mk_surjective M b
    rw [← (taggedL1Mk M).map_mul, norm_taggedL1Mk, norm_taggedL1Mk, norm_taggedL1Mk]
    exact taggedCovarianceNorm_mul_general M p q

instance taggedL1NormOne (M : ℕ) : NormOneClass (TaggedL1Algebra M) where
  norm_one := by
    rw [← (taggedL1Mk M).map_one, norm_taggedL1Mk, taggedCovarianceNorm_one]

/-- Coefficients give an isometry to the finite complex `ℓ¹` space. -/
theorem taggedL1Coefficients_isometry (M : ℕ) : Isometry (taggedL1CoefficientsEquiv M) :=
  fun _ _ => rfl

instance taggedL1CompleteSpace (M : ℕ) : CompleteSpace (TaggedL1Algebra M) :=
  ((taggedL1Coefficients_isometry M).isUniformInducing.completeSpace_congr
    (taggedL1CoefficientsEquiv M).surjective).mpr inferInstance

private theorem taggedCovarianceNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (M : ℕ) (a : 𝕜) (p : TagPolynomial) :
    taggedCovarianceNorm M (a • p) = ‖a‖ * taggedCovarianceNorm M p := by
  unfold taggedCovarianceNorm
  simp only [MvPolynomial.coeff_smul, norm_smul, Finset.mul_sum]

noncomputable instance taggedL1NormedAlgebraComplex (M : ℕ) : NormedAlgebra ℂ (TaggedL1Algebra M) where
  norm_smul_le a b := by
    obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M b
    change ‖(Ideal.Quotient.mkₐ ℂ (discardedTaggedIdeal M)) (a • p)‖ ≤ ‖a‖ * ‖taggedL1Mk M p‖
    exact le_of_eq (by
      change ‖taggedL1Mk M (a • p)‖ = _
      rw [norm_taggedL1Mk, norm_taggedL1Mk, taggedCovarianceNorm_smul])

noncomputable instance taggedL1NormedAlgebraReal (M : ℕ) : NormedAlgebra ℝ (TaggedL1Algebra M) where
  norm_smul_le a b := by
    obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M b
    change ‖(Ideal.Quotient.mkₐ ℝ (discardedTaggedIdeal M)) (a • p)‖ ≤ ‖a‖ * ‖taggedL1Mk M p‖
    exact le_of_eq (by
      change ‖taggedL1Mk M (a • p)‖ = _
      rw [norm_taggedL1Mk, norm_taggedL1Mk, taggedCovarianceNorm_smul])

/-- Linear isometry with the finite complex coefficient space. The algebra
    uses truncated convolution while this isometry retains only the linear structure. -/
def taggedL1LinearIsometryEquiv (M : ℕ) : TaggedL1Algebra M ≃ₗᵢ[ℂ] TaggedL1Coefficients M where
  toLinearEquiv :=
    { (taggedL1CoefficientsEquiv M) with
      map_smul' := fun a b => by
        obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M b
        ext d
        change MvPolynomial.coeff (covarianceTag d.1) (a • p) =
          a • MvPolynomial.coeff (covarianceTag d.1) p
        exact MvPolynomial.coeff_smul _ _ _ }
  norm_map' := by intro x; rfl

end PAM4D
