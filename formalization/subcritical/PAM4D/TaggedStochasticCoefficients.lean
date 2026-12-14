import PAM4D.TaggedStochasticTrajectory

/-!
# Fourier projection of the two actual physical tags
-/

open Filter Function Finset MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section

namespace PAM4D

/-- Extract one retained coefficient as a continuous linear observable. -/
def taggedL1CoefficientCLM (M : ℕ) (d : ↥(covarianceDegrees M)) : TaggedL1Algebra M →L[ℂ] ℂ :=
  (PiLp.proj (𝕜 := ℂ) 1 (fun _ : ↥(covarianceDegrees M) => ℂ) d).comp
    (taggedL1LinearIsometryEquiv M).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem taggedL1CoefficientCLM_mk (M : ℕ) (d : ↥(covarianceDegrees M)) (p : TagPolynomial) :
    taggedL1CoefficientCLM M d (taggedL1Mk M p) = MvPolynomial.coeff (covarianceTag d.1) p := rfl

theorem taggedL1CoefficientCLM_slotMonomial {V : Type*} [Fintype V] (M : ℕ)
    (d : ↥(covarianceDegrees M)) (labels : V → Fin 2) (n : V → ℕ) :
    taggedL1CoefficientCLM M d (taggedSlotMonomial M labels n) =
      if taggedSlotDegree labels n = covarianceTag d.1 then 1 else 0 := by
  rw [taggedSlotMonomial, taggedL1CoefficientCLM_mk, MvPolynomial.coeff_monomial]

theorem taggedSlotMonomial_eq_prod {V : Type*} [Fintype V] (M : ℕ) (label : V → Fin 2) (n : V → ℕ) :
    taggedSlotMonomial M label n = taggedL1Mk M (∏ i, MvPolynomial.X (label i) ^ n i) := by
  unfold taggedSlotMonomial taggedSlotDegree
  congr 1
  symm
  change (∏ i ∈ (Finset.univ : Finset V), (MvPolynomial.X (label i) : TagPolynomial) ^ n i) = _
  generalize (Finset.univ : Finset V) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hs, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, mul_one]

theorem taggedSlotDegree_total {V : Type*} [Fintype V] (label : V → Fin 2) (n : V → ℕ) :
    taggedSlotDegree label n 0 + taggedSlotDegree label n 1 = ∑ i, n i := by
  unfold taggedSlotDegree
  simp_rw [Finsupp.finset_sum_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize label i = l
  fin_cases l <;> simp

/-- Oversized degree tuples disappear from the actual algebra-valued
trajectory exactly, even when both slots use the same formal label. -/
theorem taggedSlotMonomial_eq_zero_of_degree {V : Type*} [Fintype V] {M : ℕ}
    (label : V → Fin 2) (n : V → ℕ) (h : M < ∑ i, n i) : taggedSlotMonomial M label n = 0 := by
  rw [taggedSlotMonomial, ← map_zero (taggedL1Mk M), taggedL1Mk_eq_mk]
  intro d hd
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, if_neg]
  intro hEq
  have hD := taggedSlotDegree_total label n
  rw [hEq] at hD
  have hSum : d.1 + d.2 = ∑ i, n i := by simpa [covarianceTag] using hD
  exact (not_le_of_gt h) (hSum ▸ mem_covarianceDegrees.mp hd)

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}
variable (L : ℝ) [Fact (0 < L)] {u : ℂ}

/-- Each retained coefficient is the sum over its exact insertion-degree
tuples on the common physical sample. -/
theorem taggedPhysicalStochasticPath4_coefficient (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) (d : ↥(covarianceDegrees M)) :
    taggedL1CoefficientCLM M d (taggedPhysicalStochasticPath4 (P := P) L hu huRe label m G Q M J f hJI x A s) =
      ∑ n : V → Fin (M + 1), if taggedSlotDegree label (fun i => (n i : ℕ)) = covarianceTag d.1 then
        taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n J f hJI x A s else 0 := by
  unfold taggedPhysicalStochasticPath4
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [(taggedL1CoefficientCLM M d).map_smul, taggedL1CoefficientCLM_slotMonomial]
  split <;> simp

private theorem taggedSlotDegree_two_ne {M : ℕ} (hM : 2 ≤ M) (n : Fin 2 → Fin (M + 1))
    (hne : n ≠ fun _ => ⟨1,by omega⟩) :
    taggedSlotDegree id (fun i => (n i : ℕ)) ≠ covarianceTag (1,1) := by
  intro h
  apply hne
  funext i
  apply Fin.ext
  have hi := DFunLike.congr_fun h i
  fin_cases i <;> simpa [taggedSlotDegree, Fin.sum_univ_two, covarianceTag] using hi

/-- For two distinct formal slots the `z₀ z₁` coefficient is exactly the
physical covariance with one insertion in each slot. This statement
allows arbitrary unequal physical masses. -/
theorem taggedPhysicalStochasticPath4_twoTagCoefficient (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) {M : ℕ} (hM : 2 ≤ M)
    (J f : Fin 2 → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : Fin 2 → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) :
    let d : ↥(covarianceDegrees M) := ⟨(1,1), mem_covarianceDegrees.mpr (by simpa using hM)⟩
    let n : Fin 2 → Fin (M + 1) := fun _ => ⟨1,by omega⟩
    taggedL1CoefficientCLM M d (taggedPhysicalStochasticPath4 (P := P) L hu huRe id m G Q M J f hJI x A s) =
      taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n J f hJI x A s := by
  intro d n
  rw [taggedPhysicalStochasticPath4_coefficient, sum_eq_single n]
  · rw [if_pos]
    change taggedSlotDegree id (fun _ : Fin 2 => 1) = covarianceTag (1,1)
    simp only [taggedSlotDegree, Fin.sum_univ_two, id_eq, covarianceTag]
  · intro j _ hj
    exact if_neg (taggedSlotDegree_two_ne hM j hj)
  · simp

/-- A Fourier integral and the retained tag coefficient commute with the
actual Bochner integral of the physical path. -/
theorem taggedL1CoefficientCLM_fourier {X : Type*} [MeasurableSpace X] (μ : Measure X) (M : ℕ)
    (d : ↥(covarianceDegrees M)) (χ : X → ℂ) (F : X → TaggedL1Algebra M)
    (h : Integrable (fun x => χ x • F x) μ) :
    taggedL1CoefficientCLM M d (∫ x, χ x • F x ∂μ) =
      ∫ x, χ x * taggedL1CoefficientCLM M d (F x) ∂μ := by
  calc
    _ = ∫ x, taggedL1CoefficientCLM M d (χ x • F x) ∂μ :=
      ((ContinuousLinearMap.restrictScalars ℝ (taggedL1CoefficientCLM M d)).integral_comp_comm h).symm
    _ = _ := by simp only [map_smul, smul_eq_mul]

/-- Sum every retained coefficient by setting both formal tags to one. -/
def taggedL1EvaluateOneCLM (M : ℕ) : TaggedL1Algebra M →L[ℂ] ℂ :=
  ∑ d : ↥(covarianceDegrees M), taggedL1CoefficientCLM M d

theorem taggedL1EvaluateOneCLM_norm_le {M : ℕ} (a : TaggedL1Algebra M) :
    ‖taggedL1EvaluateOneCLM M a‖ ≤ ‖a‖ := by
  obtain ⟨p,rfl⟩ := taggedL1Mk_surjective M a
  unfold taggedL1EvaluateOneCLM
  simp only [ContinuousLinearMap.sum_apply, taggedL1CoefficientCLM_mk, norm_taggedL1Mk, taggedCovarianceNorm]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_attach (covarianceDegrees M) (fun d => ‖MvPolynomial.coeff (covarianceTag d) p‖)

theorem taggedL1EvaluateOneCLM_sub_le {M : ℕ} (a b : TaggedL1Algebra M) :
    ‖taggedL1EvaluateOneCLM M a - taggedL1EvaluateOneCLM M b‖ ≤ ‖a - b‖ := by
  rw [← map_sub]
  exact taggedL1EvaluateOneCLM_norm_le _

theorem taggedL1EvaluateOneCLM_slotMonomial {V : Type*} [Fintype V] (M : ℕ) (label : V → Fin 2) (n : V → ℕ) :
    taggedL1EvaluateOneCLM M (taggedSlotMonomial M label n) = if (∑ i, n i) ≤ M then 1 else 0 := by
  split_ifs with h
  · let e := taggedSlotDegree label n
    let d : ↥(covarianceDegrees M) := ⟨(e 0,e 1), mem_covarianceDegrees.mpr (by rw [taggedSlotDegree_total]; exact h)⟩
    have hd : e = covarianceTag d.1 := by
      ext i
      fin_cases i <;> simp [d, covarianceTag]
    simp only [taggedL1EvaluateOneCLM, ContinuousLinearMap.sum_apply, taggedL1CoefficientCLM_slotMonomial]
    rw [sum_eq_single d, if_pos hd]
    · intro v _ hv
      exact if_neg fun he => hv (Subtype.ext (covarianceTag_injective (he.symm.trans hd)))
    · simp
  · rw [taggedSlotMonomial_eq_zero_of_degree label n (lt_of_not_ge h), map_zero]

/-- Setting both tags to one gives exactly the sum of the actual physical
coefficients inside the total-degree cutoff. -/
theorem taggedPhysicalStochasticPath4_evaluateOne (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) :
    taggedL1EvaluateOneCLM M (taggedPhysicalStochasticPath4 (P := P) L hu huRe label m G Q M J f hJI x A s) =
      ∑ n : V → Fin (M + 1), if (∑ i, (n i : ℕ)) ≤ M then
        taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n J f hJI x A s else 0 := by
  unfold taggedPhysicalStochasticPath4
  rw [map_sum]
  apply sum_congr rfl
  intro n _
  rw [(taggedL1EvaluateOneCLM M).map_smul, taggedL1EvaluateOneCLM_slotMonomial]
  split <;> simp

end PAM4D
