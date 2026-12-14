import PAM4D.TaggedStochasticCoefficients
import PAM4D.Scalar

/-!
# Actual high-odd and linear tagged covariance selection
-/

open Filter Function Finset MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

/-- Separate tag degrees as the two physical slot degrees. -/
def taggedTwoSlotDegreeTuple {M : ℕ} (d : ↥(covarianceDegrees M)) : Fin 2 → Fin (M + 1) := by
  have hd := mem_covarianceDegrees.mp d.2
  exact ![⟨d.1.1,by omega⟩,⟨d.1.2,by omega⟩]

private theorem taggedSlotDegree_two_slot (M : ℕ) (n : Fin 2 → Fin (M + 1)) :
    taggedSlotDegree id (fun i => (n i : ℕ)) = covarianceTag (n 0,n 1) := by
  simp only [taggedSlotDegree, Fin.sum_univ_two, id_eq, covarianceTag]

/-- With distinct tags, any choice of one physical degree per slot is
recovered exactly. This also applies when the scalar inputs are terminal
resolvent cumulants. -/
theorem taggedL1CoefficientCLM_twoSlot_sum (M : ℕ) (d : ↥(covarianceDegrees M))
    (F : (Fin 2 → Fin (M + 1)) → ℂ) :
    taggedL1CoefficientCLM M d (∑ n : Fin 2 → Fin (M + 1), F n • taggedSlotMonomial M id (fun i => (n i : ℕ))) =
      F (taggedTwoSlotDegreeTuple d) := by
  let t := taggedTwoSlotDegreeTuple d
  have hd : ((t 0 : ℕ), (t 1 : ℕ)) = d.1 := by
    cases d with
    | mk d hd => cases d; rfl
  rw [map_sum, sum_eq_single t]
  · rw [(taggedL1CoefficientCLM M d).map_smul, taggedL1CoefficientCLM_slotMonomial,
      taggedSlotDegree_two_slot, hd, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [(taggedL1CoefficientCLM M d).map_smul, taggedL1CoefficientCLM_slotMonomial, taggedSlotDegree_two_slot, if_neg,
      smul_zero]
    intro he
    have hTuple := covarianceTag_injective (he.trans (congrArg covarianceTag hd.symm))
    have h₀ := congrArg Prod.fst hTuple
    have h₁ := congrArg Prod.snd hTuple
    apply hj
    funext i
    fin_cases i
    · exact Fin.ext h₀
    · exact Fin.ext h₁
  · simp

/-- The high odd coefficient paired with the linear second slot. -/
def taggedWardBidegree {M N : ℕ} (hCut : 2 * N + 2 ≤ M) (q : Fin (N + 1)) : ↥(covarianceDegrees M) :=
  ⟨(2 * (q : ℕ) + 1,1), mem_covarianceDegrees.mpr (by have := q.isLt; omega)⟩

/-- The susceptibility Ward selection as a continuous observable of the
actual retained tag algebra. -/
def taggedL1WardSelectionCLM (M N : ℕ) (hCut : 2 * N + 2 ≤ M) : TaggedL1Algebra M →L[ℂ] ℂ :=
  ∑ q : Fin (N + 1), taggedL1CoefficientCLM M (taggedWardBidegree hCut q)

theorem taggedL1WardSelectionCLM_norm_le {M N : ℕ} (hCut : 2 * N + 2 ≤ M) (a : TaggedL1Algebra M) :
    ‖taggedL1WardSelectionCLM M N hCut a‖ ≤ ‖a‖ := by
  obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M a
  have hSubset : taggedMonomials N ⊆ covarianceDegrees M := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨q,hq,rfl⟩
    exact mem_covarianceDegrees.mpr (by have := Finset.mem_range.mp hq; omega)
  unfold taggedL1WardSelectionCLM
  simp only [ContinuousLinearMap.sum_apply, taggedL1CoefficientCLM_mk, taggedWardBidegree, norm_taggedL1Mk,
    taggedCovarianceNorm]
  rw [Fin.sum_univ_eq_sum_range (fun q => MvPolynomial.coeff (covarianceTag (2 * q + 1,1)) p) (N + 1)]
  exact taggedSelection_bound N (fun d => MvPolynomial.coeff (covarianceTag d) p) hSubset

theorem taggedL1WardSelectionCLM_sub_le {M N : ℕ} (hCut : 2 * N + 2 ≤ M) (a b : TaggedL1Algebra M) :
    ‖taggedL1WardSelectionCLM M N hCut a - taggedL1WardSelectionCLM M N hCut b‖ ≤ ‖a - b‖ := by
  rw [← map_sub]
  exact taggedL1WardSelectionCLM_norm_le hCut _

/-- The Ward observable selects exactly the physical high-odd and linear
slot-degree tuples. -/
theorem taggedL1WardSelectionCLM_twoSlot_sum {M N : ℕ} (hCut : 2 * N + 2 ≤ M)
    (F : (Fin 2 → Fin (M + 1)) → ℂ) :
    taggedL1WardSelectionCLM M N hCut
        (∑ n : Fin 2 → Fin (M + 1), F n • taggedSlotMonomial M id (fun i => (n i : ℕ))) =
      ∑ q : Fin (N + 1), F (taggedTwoSlotDegreeTuple (taggedWardBidegree hCut q)) := by
  simp only [taggedL1WardSelectionCLM, ContinuousLinearMap.sum_apply, taggedL1CoefficientCLM_twoSlot_sum]

end PAM4D
