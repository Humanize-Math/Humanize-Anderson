import PAM4D.DomainFlowContractivity
import PAM4D.TorusDysonContinuity
import PAM4D.TorusDysonResolvent

/-! Positivity of the actual torus generator improves the literal
Dyson operator growth to contraction. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal ContinuousMap InnerProductSpace Interval Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem torusFreeDomain_dense : Dense (torusFreeDomain L : Set (PhysicalTorusL2 L)) := by
  have hOne : 0 < (1 : ℂ).re := by simp
  have hMode (k : Grid 4) : torusOperatorMode L k ∈ torusFreeDomain L := by
    let q : ℂ := squareSum (periodicFrequency L k)
    have h : torusFreeResolvent (L := L) 1 hOne ((1 + q) • torusOperatorMode L k) = torusOperatorMode L k := by
      apply (torusOperatorFourierBasis L).repr.injective
      ext j
      rw [torusFreeResolvent_repr, map_smul]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← torusOperatorFourierBasis_apply,
        HilbertBasis.repr_self, lp.single_apply, Pi.single_apply, torusFreeResolventSymbol]
      split_ifs with hj
      · subst j
        have hNe : 1 + q ≠ 0 := by
          intro h
          have hRe := congrArg Complex.re h
          have hSq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          simp only [q, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hRe
          linarith
        rw [mul_one, inv_mul_cancel₀ hNe]
      · simp
    exact h ▸ torusFreeResolvent_in_domain 1 hOne ((1 + q) • torusOperatorMode L k)
  have hLe : Submodule.span ℂ (range (torusOperatorMode L)) ≤ torusFreeDomain L :=
    Submodule.span_le.mpr (fun x ⟨k,hk⟩ => hk ▸ hMode k)
  have hCl := Submodule.topologicalClosure_mono hLe
  rw [torusOperatorMode_span_dense] at hCl
  exact dense_iff_closure_eq.mpr (by
    change (↑((torusFreeDomain L).topologicalClosure) : Set (PhysicalTorusL2 L)) = univ
    rw [top_unique hCl]
    rfl)

theorem compactTorusDysonShiftedGenerator_eq_shift (U : C(PAMTorus L, ℂ)) (m : ℂ) :
    compactTorusDysonShiftedGenerator U m =
      shiftedDomainOperator (compactTorusDysonShiftedGenerator U 0) m := by
  ext u : 1
  simp only [compactTorusDysonShiftedGenerator, shiftedDomainOperator, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply, sub_smul,
    zero_smul, one_smul, LinearMap.zero_apply]
  abel

set_option maxHeartbeats 650000 in
theorem compactTorusDysonOperator_contracts_of_positive (U : C(PAMTorus L, ℂ))
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M)
    (hPos : ∀ u : torusFreeDomain L,
      0 ≤ (⟪(u : PhysicalTorusL2 L), compactTorusDysonShiftedGenerator U 0 u⟫_ℂ).re)
    {t : ℝ} (ht : 0 < t) :
    ‖compactTorusDysonOperator U.continuous.measurable hM hUM ht‖ ≤ 1 := by
  let T (s : ℝ) := compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s
  let A := compactTorusDysonShiftedGenerator U 0
  let a := M+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hLt (m : ℂ) (hm : a ≤ m.re) : M < m.re := by dsimp [a] at hm; linarith
  have hSm : StronglyMeasurable T := compactTorusDysonOperatorPositive_stronglyMeasurable U.continuous.measurable hM hUM
  have hTI (m : ℂ) (hm : a ≤ m.re) :
      IntegrableOn (fun s : ℝ => Complex.exp (-m*s) • T s) (Ioi 0) :=
    compactTorusDysonOperator_laplace_integrable U.continuous.measurable hM hUM m (hLt m hm)
  have hTc {t : ℝ} (ht : 0 < t) : ContinuousAt T t :=
    compactTorusDysonOperatorPositive_continuousAt U hM hUM ht
  have hLocal (f : PhysicalTorusL2 L) (b c : ℝ) :
      IntervalIntegrable (fun s => T s f) volume b c := by
    rw [intervalIntegrable_iff]
    let ν := (volume : Measure ℝ).restrict (uIoc b c)
    letI : IsFiniteMeasure ν := ⟨by
      rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hFs : StronglyMeasurable (fun s => T s f) :=
      (ContinuousLinearMap.apply ℂ (PhysicalTorusL2 L) f).continuous.comp_stronglyMeasurable hSm
    change Integrable (fun s => T s f) ν
    refine Integrable.mono' (f := fun s => T s f)
      (integrable_const (Real.exp (M * max b c) * ‖f‖)) hFs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with s hs
    by_cases h : 0 < s
    · have hsb : s ≤ max b c := hs.2
      exact ((T s).le_opNorm f).trans (mul_le_mul_of_nonneg_right
        (by
          change ‖compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s‖ ≤ _
          rw [compactTorusDysonOperatorPositive, dif_pos h]
          exact (compactTorusDysonOperator_norm_le U.continuous.measurable hM hUM h).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsb hM))) (norm_nonneg _))
    · change ‖compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s f‖ ≤ _
      rw [compactTorusDysonOperatorPositive, dif_neg h, ContinuousLinearMap.zero_apply, norm_zero]
      positivity
  have hInv (m : ℂ) (hm : a ≤ m.re) :
      ∃ R : PhysicalTorusL2 L →ₗ[ℂ] torusFreeDomain L,
        (∀ f, (R f : PhysicalTorusL2 L) = operatorLaplace m T f) ∧
        (∀ f, shiftedDomainOperator A m (R f) = f) ∧
        (∀ u, R (shiftedDomainOperator A m u) = u) := by
    obtain ⟨R,hR,hRr,hRl⟩ := compactTorusDysonLaplace_inverse U hM hUM m (hLt m hm)
    have he : shiftedDomainOperator A m = compactTorusDysonShiftedGenerator U m :=
      (compactTorusDysonShiftedGenerator_eq_shift U m).symm
    exact ⟨R,hR,by simpa only [he] using hRr,by simpa only [he] using hRl⟩
  have h := causalFlow_operatorNorm_le_one A torusFreeDomain_dense hPos T a ha hTI hSm hTc hLocal hInv ht
  change ‖compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t‖ ≤ 1 at h
  simpa only [compactTorusDysonOperatorPositive, dif_pos ht] using h

end PAM4D
