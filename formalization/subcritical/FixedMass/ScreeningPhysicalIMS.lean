import FixedMass.ScreeningPhysicalDomainPatches

/-! The exact physical IMS identity for a finite smooth square
partition, and the post-update spectral gap once its error is bounded. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

private theorem screeningPartition_square_sum {J : Type*} (s : Finset J)
    (χ : J → C(UnitTorus, ℂ)) (h : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1) (u : UnitTorusL2) :
    ∑ j ∈ s, torusMultiplication (χ j) (torusMultiplication (χ j) u) = u := by
  have hC : ∑ j ∈ s, χ j * χ j = (1 : C(UnitTorus, ℂ)) := by
    ext x
    simpa only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.one_apply, pow_two] using h x
  have hOne : torusMultiplication (1 : C(UnitTorus, ℂ)) u = u := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (1 : C(UnitTorus, ℂ)) u] with x hx
    simpa only [ContinuousMap.one_apply, one_mul] using hx
  have hM := DFunLike.congr_fun
    (congrArg (torusMultiplicationCLM : C(UnitTorus, ℂ) →L[ℂ] UnitTorusOperator) hC) u
  simp only [map_sum, torusMultiplicationCLM_apply, ContinuousLinearMap.sum_apply,
    ← torusMultiplication_mul_eq, ContinuousLinearMap.mul_apply] at hM
  exact hM.trans hOne

theorem screeningPartition_norm_sq_sum {J : Type*} (s : Finset J)
    (χ : J → C(UnitTorus, ℂ)) (hReal : ∀ j x, conj (χ j x) = χ j x)
    (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1) (u : UnitTorusL2) :
    ∑ j ∈ s, ‖torusMultiplication (χ j) u‖ ^ 2 = ‖u‖ ^ 2 := by
  calc
    _ = ∑ j ∈ s, (⟪u,torusMultiplication (χ j) (torusMultiplication (χ j) u)⟫_ℂ).re := by
      apply Finset.sum_congr rfl
      intro j _
      rw [torusMultiplication_symmetric _ (hReal j)]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by
      rw [← Complex.re_sum, ← inner_sum, screeningPartition_square_sum s χ hPart u]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

def screeningGradientError {J : Type*} (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x))) (u : UnitTorusL2) : ℝ :=
  ∑ j ∈ s, ∑ i : Fin 4, ‖unitCutoffJetMultiplier (χ j) (hχ j) i 1 u‖ ^ 2

def screeningCorrectionDefect {J : Type*} (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (L : UnitTorusOperator) : UnitTorusOperator :=
  (∑ j ∈ s, torusMultiplication (χ j) * L * torusMultiplication (χ j)) - L

private theorem screeningPartition_bareIMS {J : Type*} (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x)))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    (m : ℝ) (u : UnitTorusDomain) :
    let e (j : J) := unitDomainCutoff (χ j) (hχ j)
    (∑ j ∈ s, (⟪(e j u : UnitTorusL2),bareDomainOperator m (e j u)⟫_ℂ).re) =
      (⟪(u : UnitTorusL2),bareDomainOperator m u⟫_ℂ).re + screeningGradientError s χ hχ (u : UnitTorusL2) := by
  let e (j : J) := unitDomainCutoff (χ j) (hχ j)
  let M (j : J) := torusMultiplication (χ j)
  let D := bareDomainOperator m
  let T (j : J) (i : Fin 4) := unitCutoffJetMultiplier (χ j) (hχ j) i 1
  let v : UnitTorusL2 := u
  let base : ℝ := (⟪v,D u⟫_ℂ).re
  let first (j : J) : ℝ := (⟪v,D (e j (e j u))⟫_ℂ).re
  let middle (j : J) : ℝ := (⟪(e j u : UnitTorusL2),D (e j u)⟫_ℂ).re
  let last (j : J) : ℝ := (⟪v,M j (M j (D u))⟫_ℂ).re
  let grad (j : J) : ℝ := ∑ i : Fin 4, ‖T j i v‖ ^ 2
  change (∑ j ∈ s, middle j) = base + ∑ j ∈ s, grad j
  have hSum : (∑ j ∈ s, e j (e j u)) = u := by
    apply Subtype.ext
    change (UnitTorusDomain.subtype (∑ j ∈ s, e j (e j u))) = v
    simp only [map_sum, Submodule.subtype_apply, e, unitDomainCutoff_coe]
    exact screeningPartition_square_sum s χ hPart v
  have hFirst : (∑ j ∈ s, first j) = base := by
    simp only [first, ← Complex.re_sum, ← inner_sum, ← map_sum, hSum, base]
  have hLast : (∑ j ∈ s, last j) = base := by
    simp only [last, ← Complex.re_sum, ← inner_sum, M, screeningPartition_square_sum s χ hPart, base]
  have hEach (j : J) : first j - (middle j + middle j) + last j = -2 * grad j := by
    have hDC := bareDomainOperator_cutoff_double_commutator m (χ j) (hχ j) u
    change D (e j (e j u)) - (M j (D (e j u)) + M j (D (e j u))) + M j (M j (D u)) =
      -(2 : ℂ) • ∑ i : Fin 4, T j i (T j i v) at hDC
    have hEnergy := congrArg (fun w : UnitTorusL2 => (⟪v,w⟫_ℂ).re) hDC
    have hSym : ⟪v,M j (D (e j u))⟫_ℂ = ⟪(e j u : UnitTorusL2),D (e j u)⟫_ℂ :=
      torusMultiplication_symmetric _ (hReal j) _ _
    have hT (i : Fin 4) : (⟪v,T j i (T j i v)⟫_ℂ).re = ‖T j i v‖ ^ 2 := by
      rw [← unitCutoffJetMultiplier_inner_symmetric (χ j) (hχ j) (hReal j) i 1]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    change (⟪v,D (e j (e j u)) - (M j (D (e j u)) + M j (D (e j u))) + M j (M j (D u))⟫_ℂ).re =
      (⟪v,-(2 : ℂ) • ∑ i : Fin 4, T j i (T j i v)⟫_ℂ).re at hEnergy
    simp only [inner_sub_right, inner_add_right, hSym, Complex.add_re, Complex.sub_re, inner_smul_right,
      inner_sum, neg_mul, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.re_sum, hT] at hEnergy
    simpa only [first, middle, last, grad, neg_mul] using hEnergy
  have hSumPair := Finset.sum_congr rfl (fun j (_ : j ∈ s) => hEach j)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hFirst, hLast] at hSumPair
  linarith only [hSumPair]

private theorem screeningPartition_bounded_form {J : Type*} (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (V : UnitTorusOperator) (u : UnitTorusL2) :
    (∑ j ∈ s, (⟪torusMultiplication (χ j) u,V (torusMultiplication (χ j) u)⟫_ℂ).re) =
      (⟪u,V u⟫_ℂ).re + (⟪u,screeningCorrectionDefect s χ V u⟫_ℂ).re := by
  simp only [screeningCorrectionDefect, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply, inner_sub_right, inner_sum, Complex.sub_re, Complex.re_sum,
    torusMultiplication_symmetric _ (hReal _)]
  ring

private theorem screeningCorrectionDefect_mul_zero {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (χ : J → C(UnitTorus, ℂ)) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    (U : ScreeningPotentialSection Ω) (sample : Ω) :
    screeningCorrectionDefect s χ (U.operator sample) = 0 := by
  ext u : 1
  simp only [screeningCorrectionDefect, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply]
  have hComm (χ' : C(UnitTorus, ℂ)) : U.operator sample (torusMultiplication χ' u) =
      torusMultiplication χ' (U.operator sample u) :=
    boundedTorusMultiplication_commutes_continuous _ _ χ' u
  simp only [hComm, screeningPartition_square_sum s χ hPart]
  exact sub_self _

theorem physicalScreenedOperator_IMS {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x)))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (U : ScreeningPotentialSection Ω) (sample : Ω) (u : UnitTorusDomain) :
    let e (j : J) := unitDomainCutoff (χ j) (hχ j)
    let A := screenedOperator m τ hm hτ (U.operator sample)
    (∑ j ∈ s, (⟪(e j u : UnitTorusL2),A (e j u)⟫_ℂ).re) =
      (⟪(u : UnitTorusL2),A u⟫_ℂ).re + screeningGradientError s χ hχ (u : UnitTorusL2) +
        (⟪(u : UnitTorusL2),screeningCorrectionDefect s χ (freeCorrection m τ hm hτ) (u : UnitTorusL2)⟫_ℂ).re := by
  dsimp only
  have hA (v : UnitTorusDomain) : screenedOperator m τ hm hτ (U.operator sample) v =
      bareDomainOperator m v + freeCorrection m τ hm hτ (v : UnitTorusL2) - U.operator sample (v : UnitTorusL2) := rfl
  simp only [hA, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [screeningPartition_bareIMS s χ hχ hReal hPart m u]
  simp only [unitDomainCutoff_coe, screeningPartition_bounded_form s χ hReal,
    screeningCorrectionDefect_mul_zero s χ hPart U sample, ContinuousLinearMap.zero_apply,
    inner_zero_right, Complex.zero_re, add_zero]
  ring

/-- A quantitative free IMS bound and the physical patch estimate give
the post-screening gap on the full common operator domain. -/
theorem physicalScreeningAdvance_gap_of_cutoffs {J Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) (sample : Ω)
    (hWidth : 0 ≤ q.width) (hδ : 0 < q.delta) (hδSmall : 3 * q.delta ≤ 2)
    (hMarks : ∀ j, ((c sample).2 j).2 ≤ 1) (s : Finset J) (y : J → UnitTorus) (χ : J → C(UnitTorus, ℂ))
    (hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x)))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    (hSupp : ∀ j ∈ s, tsupport (χ j : UnitTorus → ℂ) ⊆ Metric.closedBall (y j) (q.width / 8))
    (hError : ∀ u : UnitTorusL2, screeningGradientError s χ hχ u +
      (⟪u,screeningCorrectionDefect s χ (freeCorrection m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)) u⟫_ℂ).re ≤
        (q.delta / q.radius ^ 2) * ‖u‖ ^ 2)
    (hBefore : ∀ u : UnitTorusDomain, (q.delta / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U.operator sample) u⟫_ℂ).re)
    (u : UnitTorusDomain) :
    (3 * q.delta / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)
        ((U.advance m hm q c hc).operator sample) u⟫_ℂ).re := by
  let v (j : J) := unitDomainCutoff (χ j) (hχ j) u
  let U' := U.advance m hm q c hc
  let A := screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U'.operator sample)
  have hLocal : (∑ j ∈ s, (4 * q.delta / q.radius ^ 2) * ‖(v j : UnitTorusL2)‖ ^ 2) ≤
      ∑ j ∈ s, (⟪(v j : UnitTorusL2),A (v j)⟫_ℂ).re := by
    apply Finset.sum_le_sum
    intro j hj
    exact physicalScreeningAdvance_cutoff_gap m hm q U c hc sample hWidth hδ hδSmall hMarks
      (χ j) (hχ j) (hSupp j hj) u hBefore
  rw [← Finset.mul_sum, show (∑ j ∈ s, ‖(v j : UnitTorusL2)‖ ^ 2) = ‖(u : UnitTorusL2)‖ ^ 2 from
    screeningPartition_norm_sq_sum s χ hReal hPart (u : UnitTorusL2)] at hLocal
  have hIMS := physicalScreenedOperator_IMS s χ hχ hReal hPart hm (pow_pos q.radius_pos 2) U' sample u
  change (∑ j ∈ s, (⟪(v j : UnitTorusL2),A (v j)⟫_ℂ).re) = _ at hIMS
  rw [hIMS] at hLocal
  have hLoss := hError (u : UnitTorusL2)
  change _ ≤ (⟪(u : UnitTorusL2),A u⟫_ℂ).re
  linarith only [hLocal, hLoss, show (4 * q.delta / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 =
    (3 * q.delta / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 +
      (q.delta / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 by ring]

end FixedMass
