import PAM4D.TaggedProjectedTerminalRates

/-!
# Contractive slot relabeling of the finite tagged covariance
-/

open Function Finset
open scoped BigOperators Classical

noncomputable section

namespace PAM4D

private theorem covarianceTag_eq_of_apply4 (e : Fin 2 →₀ ℕ) : covarianceTag (e 0,e 1) = e := by
  ext i
  fin_cases i <;> simp [covarianceTag]

private theorem taggedDegreeTuple_sum4 {M : ℕ} (d : ↥(covarianceDegrees M)) :
    (∑ i, (taggedTwoSlotDegreeTuple d i : ℕ)) = d.1.1 + d.1.2 := by
  rw [Fin.sum_univ_two]
  rfl

private theorem taggedDegreeTuple_id4 {M : ℕ} (d : ↥(covarianceDegrees M)) :
    taggedSlotDegree id (fun i => (taggedTwoSlotDegreeTuple d i : ℕ)) = covarianceTag d.1 := by
  unfold taggedSlotDegree
  rw [Fin.sum_univ_two]
  rfl

private theorem taggedRetagMonomial_norm4 {M : ℕ} (label : Fin 2 → Fin 2) (d : ↥(covarianceDegrees M)) :
    ‖taggedSlotMonomial M label (fun i => (taggedTwoSlotDegreeTuple d i : ℕ))‖ = 1 := by
  let e := taggedSlotDegree label (fun i => (taggedTwoSlotDegreeTuple d i : ℕ))
  let f := (e 0,e 1)
  have he : covarianceTag f = e := covarianceTag_eq_of_apply4 e
  have hf : f ∈ covarianceDegrees M := by
    refine mem_covarianceDegrees.mpr ?_
    change e 0+e 1 ≤ M
    rw [taggedSlotDegree_total,taggedDegreeTuple_sum4]
    exact mem_covarianceDegrees.mp d.2
  unfold taggedSlotMonomial
  change ‖taggedL1Mk M (MvPolynomial.monomial e 1)‖ = _
  rw [norm_taggedL1Mk,taggedCovarianceNorm,sum_eq_single f]
  · rw [MvPolynomial.coeff_monomial,he,if_pos rfl,norm_one]
  · intro j _ hj
    rw [MvPolynomial.coeff_monomial,if_neg (fun h => hj (covarianceTag_injective (h.symm.trans he.symm))),norm_zero]
  · exact fun h => (h hf).elim

/-- Rename either physical slot, including placing both slots under the
same formal tag for diagonal covariance entries. Coefficients with the
same new bidegree are added. -/
def taggedL1RelabelCLM4 (M : ℕ) (label : Fin 2 → Fin 2) : TaggedL1Algebra M →L[ℂ] TaggedL1Algebra M :=
  ∑ d : ↥(covarianceDegrees M), (taggedL1CoefficientCLM M d).smulRight
    (taggedSlotMonomial M label (fun i => (taggedTwoSlotDegreeTuple d i : ℕ)))

theorem taggedL1RelabelCLM4_norm_le (M : ℕ) (label : Fin 2 → Fin 2) (b : TaggedL1Algebra M) :
    ‖taggedL1RelabelCLM4 M label b‖ ≤ ‖b‖ := by
  obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M b
  simp only [taggedL1RelabelCLM4,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul,taggedRetagMonomial_norm4,mul_one,taggedL1CoefficientCLM_mk,norm_taggedL1Mk,taggedCovarianceNorm]
  exact Finset.sum_attach (covarianceDegrees M) (fun d => ‖MvPolynomial.coeff (covarianceTag d) p‖)

theorem taggedL1RelabelCLM4_sub_le {M : ℕ} (label : Fin 2 → Fin 2) (a b : TaggedL1Algebra M) :
    ‖taggedL1RelabelCLM4 M label a-taggedL1RelabelCLM4 M label b‖ ≤ ‖a-b‖ := by
  rw [← (taggedL1RelabelCLM4 M label).map_sub]
  exact taggedL1RelabelCLM4_norm_le M label _

theorem taggedL1RelabelCLM4_id (M : ℕ) (b : TaggedL1Algebra M) : taggedL1RelabelCLM4 M id b = b := by
  obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M b
  rw [← taggedL1Mk_truncate M p]
  simp only [taggedL1RelabelCLM4,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    taggedL1CoefficientCLM_mk,taggedSlotMonomial,taggedDegreeTuple_id4,
    coeff_taggedTruncate _ (Subtype.property _)]
  unfold taggedTruncate taggedArrayPoly
  rw [map_sum, ← Finset.sum_attach (covarianceDegrees M)]
  apply Finset.sum_congr rfl
  intro d _
  let c := MvPolynomial.coeff (covarianceTag d.1) p
  change c • taggedL1Mk M (MvPolynomial.monomial (covarianceTag d.1) (1 : ℂ)) =
    taggedL1Mk M (MvPolynomial.monomial (covarianceTag d.1) c)
  have h := (Ideal.Quotient.mkₐ ℂ (discardedTaggedIdeal M)).toLinearMap.map_smul
    c (MvPolynomial.monomial (covarianceTag d.1) (1 : ℂ))
  simpa only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using h.symm

set_option maxHeartbeats 650000 in
theorem taggedL1RelabelCLM4_slotMonomial (M : ℕ) (label : Fin 2 → Fin 2) (n : Fin 2 → ℕ) :
    taggedL1RelabelCLM4 M label (taggedSlotMonomial M id n) = taggedSlotMonomial M label n := by
  by_cases hn : ∑ i, n i ≤ M
  · let d : ↥(covarianceDegrees M) := ⟨(n 0,n 1),mem_covarianceDegrees.mpr (by simpa only [Fin.sum_univ_two] using hn)⟩
    have hId : taggedSlotDegree id n = covarianceTag d.1 := by
      unfold taggedSlotDegree
      rw [Fin.sum_univ_two]
      rfl
    simp only [taggedL1RelabelCLM4, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      taggedSlotMonomial, taggedL1CoefficientCLM_mk, hId]
    rw [Finset.sum_eq_single d]
    · rw [MvPolynomial.coeff_monomial,if_pos rfl,one_smul]
      congr 2
    · intro k _ hne
      rw [MvPolynomial.coeff_monomial,if_neg (fun h => hne (Subtype.ext (covarianceTag_injective h.symm))), zero_smul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [taggedSlotMonomial_eq_zero_of_degree id n (lt_of_not_ge hn), map_zero,
      taggedSlotMonomial_eq_zero_of_degree label n (lt_of_not_ge hn)]

set_option maxHeartbeats 850000 in
/-- Placing paired physical coefficients under the same retained tag
commutes with the finite truncated product. In particular diagonal
covariance entries preserve the scalar split fields. -/
theorem taggedL1RelabelCLM4_mul (M : ℕ) (label : Fin 2 → Fin 2) (a b : TaggedL1Algebra M) :
    taggedL1RelabelCLM4 M label (a*b) = taggedL1RelabelCLM4 M label a * taggedL1RelabelCLM4 M label b := by
  let c (x : TaggedL1Algebra M) (d : ↥(covarianceDegrees M)) := taggedL1CoefficientCLM M d x
  let e (d : ↥(covarianceDegrees M)) := fun i => (taggedTwoSlotDegreeTuple d i : ℕ)
  have h (x : TaggedL1Algebra M) :
      x = ∑ d : ↥(covarianceDegrees M), c x d • taggedSlotMonomial M id (e d) :=
    (taggedL1RelabelCLM4_id M x).symm.trans (by
      simp only [taggedL1RelabelCLM4,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,c,e])
  calc
    taggedL1RelabelCLM4 M label (a*b) = taggedL1RelabelCLM4 M label
        ((∑ d : ↥(covarianceDegrees M), c a d • taggedSlotMonomial M id (e d)) *
          (∑ d : ↥(covarianceDegrees M), c b d • taggedSlotMonomial M id (e d))) := congrArg₂
            (fun x y => taggedL1RelabelCLM4 M label (x*y)) (h a) (h b)
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_smul_comm,map_smul,taggedSlotMonomial_mul,
        taggedL1RelabelCLM4_slotMonomial]
      simp only [taggedL1RelabelCLM4,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
        Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,taggedSlotMonomial_mul,c,e]

private theorem taggedSlotDegree_relabel4 (f g : Fin 2 → Fin 2) (n : Fin 2 → ℕ) :
    taggedSlotDegree f (fun i => taggedSlotDegree g n i) = taggedSlotDegree (f ∘ g) n := by
  have h (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases h (g 0) with (ha | ha) <;> rcases h (g 1) with (hb | hb) <;>
    simp [taggedSlotDegree, Fin.sum_univ_two, Finsupp.single_apply, Function.comp_apply, ha,hb,
      Finsupp.single_add, add_comm]

theorem taggedL1RelabelCLM4_slotMonomial_relabel (M : ℕ) (f g : Fin 2 → Fin 2) (n : Fin 2 → ℕ) :
    taggedL1RelabelCLM4 M f (taggedSlotMonomial M g n) = taggedSlotMonomial M (f ∘ g) n := by
  let d (i : Fin 2) := taggedSlotDegree g n i
  have hD : taggedSlotMonomial M id d = taggedSlotMonomial M g n := by
    unfold taggedSlotMonomial
    rw [show taggedSlotDegree id d = taggedSlotDegree g n from taggedSlotDegree_relabel4 id g n]
  rw [← hD, taggedL1RelabelCLM4_slotMonomial]
  unfold taggedSlotMonomial
  rw [show taggedSlotDegree f d = taggedSlotDegree (f ∘ g) n from taggedSlotDegree_relabel4 f g n]

theorem taggedL1RelabelCLM4_comp (M : ℕ) (f g : Fin 2 → Fin 2) (b : TaggedL1Algebra M) :
    taggedL1RelabelCLM4 M f (taggedL1RelabelCLM4 M g b) = taggedL1RelabelCLM4 M (f ∘ g) b := by
  have h (g : Fin 2 → Fin 2) : taggedL1RelabelCLM4 M g b =
      ∑ d : ↥(covarianceDegrees M), taggedL1CoefficientCLM M d b •
        taggedSlotMonomial M g (fun i => (taggedTwoSlotDegreeTuple d i:ℕ)) := by
    simp only [taggedL1RelabelCLM4,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  rw [h g,h (f ∘ g),map_sum]
  simp only [map_smul,taggedL1RelabelCLM4_slotMonomial_relabel]

end PAM4D
