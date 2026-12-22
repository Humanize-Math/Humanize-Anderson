import Critical.StayTerms

/-! Momentum conservation of the quadratic mean. A single translated
coupling sends both copies of W and the Green multiplier together. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g : ℝ} (a : Source Q d S) (k l : Grid 4)

theorem quad_meas (g : ℝ) : Measurable (a.quad k l g) :=
  (show Continuous (fun v : UnitTorusL2 => ⟪torusOperatorMode 1 l,v⟫_ℂ) by fun_prop).measurable.comp
    (a.W_apply (a.mp₁ g k))

variable (hg : 0 < g) (hs : 0 < S)
include hg hs

theorem quad_offdiag (h : Covariant Q d) (hl : l ≠ k) :
    (∫ x, a.quad k l g x ∂(Q : Measure Ω)) = 0 := by
  have hn : ∃ z : UnitTorus, torusOperatorModeFn 1 l z ≠ torusOperatorModeFn 1 k z := by
    by_contra! hh
    apply hl
    apply (torusOperatorMode_orthonormal 1).linearIndependent.injective
    apply Lp.ext
    filter_upwards [torusOperatorMode_coe (L := 1) k,torusOperatorMode_coe (L := 1) l]
      with z hk hl'
    rw [hk,hl',hh]
  obtain ⟨z,hz⟩ := hn
  obtain ⟨π,h₁,h₂,ht⟩ := h z
  let T := torusTranslationIsometry z
  let c (j : Grid 4) := conj (torusOperatorModeFn 1 j z)
  have hc : T (torusOperatorMode 1 k) = c k • torusOperatorMode 1 k := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    rw [repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    by_cases hj : j = k
    · rw [hj]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
        (torusOperatorMode_orthonormal 1).inner_eq_zero hj,mul_zero,mul_zero]
  have hJ (u : UnitTorusL2) : a.kernel g (T u) = T (a.kernel g u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    rw [a.kernel_repr hg hs,repr_shift,repr_shift,a.kernel_repr hg hs,mul_assoc]
  have he : ∀ᵐ x ∂π, a.quad k l g x.2*c k = a.quad k l g x.1*c l := by
    filter_upwards [ht] with x hx
    have hw (u : UnitTorusL2) : a.W x.2 (T u) = T (a.W x.1 u) := by
      simp only [W,ContinuousLinearMap.sub_apply,T,potential,ContinuousLinearMap.smul_apply,
        a.mean_shift h,hx,map_sub,map_smul]
    have hq := repr_shift z (a.W x.1 (a.p₁ g k x.1)) l
    change (torusOperatorFourierBasis 1).repr (T (a.W x.1 (a.p₁ g k x.1))) l = _ at hq
    rw [← hw,p₁,← hJ,← hw,hc,map_smul,map_smul,map_smul,
      HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      inner_smul_right,mul_comm] at hq
    exact hq
  have eq := integral_congr_ae he
  rw [integral_mul_const,integral_mul_const,
    ← integral_map measurable_snd.aemeasurable (a.quad_meas k l g).aestronglyMeasurable,
    ← integral_map measurable_fst.aemeasurable (a.quad_meas k l g).aestronglyMeasurable,
    h₁,h₂] at eq
  exact (mul_eq_mul_left_iff.mp eq).resolve_left (fun e =>
    hz (by simpa only [c,starRingEnd_self_apply] using congrArg conj e.symm))

theorem y_repr (h : Covariant Q d) (x : Ω) :
    (torusOperatorFourierBasis 1).repr (a.y g k x) l =
      a.quad k l g x - ∫ w, a.quad k l g w ∂(Q : Measure Ω) := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,y,inner_sub_right,
    inner_smul_right,orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1)]
  by_cases hl : l = k
  · subst l
    have ht (w : Ω) : a.quad k k g w = (a.entry g k w:ℂ) := by
      change a.quad k k g w = ((a.quad k k g w).re:ℂ)
      symm
      apply Complex.conj_eq_iff_re.mp
      rw [quad,← a.symmetric,p₁,a.root_energy hg hs,inner_conj_symm]
    rw [if_pos rfl,mul_one,z,← integral_complex_ofReal]
    exact congrArg (a.quad k k g x - ·) (integral_congr_ae (.of_forall fun w => (ht w).symm))
  · rw [if_neg hl,mul_zero,a.quad_offdiag k l hg hs h hl]
    rfl

end Critical.Stay.Source
