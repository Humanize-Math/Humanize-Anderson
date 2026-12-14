import FixedMass.ScreeningWeightedSchur

/-! Weighted estimates for the physical correction in localized equations. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem norm_integral_torusKernel_weighted_pair_le_of_schur
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K)
    {Q : UnitTorus × UnitTorus → ℝ} (hQ : Measurable Q)
    {D C : ℝ} (hC : 0 ≤ C) (hD : ∀ z, Q z ≤ D)
    (ψ θ : C(UnitTorus, ℝ))
    (hDom : ∀ z, ‖K z‖ * Real.exp (-(ψ z.1 + θ z.2)) ≤ Q z)
    (hRow : ∀ x : UnitTorus, (∫ y : UnitTorus, Q (x,y)) ≤ C)
    (hCol : ∀ y : UnitTorus, (∫ x : UnitTorus, Q (x,y)) ≤ C)
    (u v : UnitTorusL2) :
    ‖∫ z : UnitTorus × UnitTorus, conj (v z.1) * K z * u z.2
        ∂((volume : Measure UnitTorus).prod volume)‖ ≤
      C * ‖torusMultiplication (unitTorusExponentialWeight ψ) v‖ *
        ‖torusMultiplication (unitTorusExponentialWeight θ) u‖ := by
  let μ : Measure UnitTorus := volume
  let ν := μ.prod μ
  let K' (z : UnitTorus × UnitTorus) := K z * (Real.exp (-(ψ z.1 + θ z.2)) : ℂ)
  let V := torusMultiplication (unitTorusExponentialWeight ψ) v
  let U := torusMultiplication (unitTorusExponentialWeight θ) u
  have hK' : Measurable K' := hK.mul (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp (((ψ.continuous.measurable.comp measurable_fst).add
      (θ.continuous.measurable.comp measurable_snd)).neg)))
  have hK'D (z : UnitTorus × UnitTorus) : ‖K' z‖ ≤ Q z := by
    dsimp only [K']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hDom z
  have hEq : (∫ z, conj (v z.1) * K z * u z.2 ∂ν) =
      ∫ z, conj (V z.1) * K' z * U z.2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (torusMultiplication_coe (unitTorusExponentialWeight ψ) v),
      Measure.quasiMeasurePreserving_snd.ae
      (torusMultiplication_coe (unitTorusExponentialWeight θ) u)] with z hv hu
    change V z.1 = (Real.exp (ψ z.1) : ℂ) * v z.1 at hv
    change U z.2 = (Real.exp (θ z.2) : ℂ) * u z.2 at hu
    have hExp : Real.exp (ψ z.1) * Real.exp (-(ψ z.1 + θ z.2)) * Real.exp (θ z.2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show ψ z.1 + -(ψ z.1 + θ z.2) + θ z.2 = 0 by ring, Real.exp_zero]
    have hProd := congrArg Complex.ofReal hExp
    simp only [Complex.ofReal_mul, Complex.ofReal_one] at hProd
    rw [hv, hu, map_mul, Complex.conj_ofReal]
    dsimp only [K']
    linear_combination -(conj (v z.1) * K z * u z.2) * hProd
  rw [hEq]
  exact norm_integral_torusKernel_pair_le_of_schur hK' hQ hC hD hK'D hRow hCol U V

private theorem unitTorusExponentialWeight_neg_mul_self (ψ : C(UnitTorus, ℝ)) :
    unitTorusExponentialWeight (-ψ) * unitTorusExponentialWeight ψ = 1 := by
  ext x
  change (Real.exp (-ψ x) : ℂ) * (Real.exp (ψ x) : ℂ) = 1
  rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]

/-- A weight with sufficiently small metric variation preserves the
physical inverse-square scale of the free-correction operator. -/
theorem exists_norm_freeCorrection_exponential_weight_le {m : ℝ} (hm : 0 < m) :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ ψ : C(UnitTorus, ℝ),
      (∀ x y, ψ x - ψ y ≤ β * (dist x y / r)) → ∀ u : UnitTorusL2,
      let W := torusMultiplication (unitTorusExponentialWeight ψ)
      ‖W (freeCorrection m (r ^ 2) hm (pow_pos hr 2) u)‖ ≤ (C / r ^ 2) * ‖W u‖ := by
  obtain ⟨β,C,hβ,hC,hSchur⟩ := exists_freeCorrectionKernel_exponential_schur_bound hm
  refine ⟨β,C,hβ,hC,?_⟩
  intro r hr hr₁ hStep ψ hψ u W
  let L := freeCorrection m (r ^ 2) hm (pow_pos hr 2)
  let v := W (L u)
  let K := freeCorrectionKernel m (r ^ 2)
  let Q (z : UnitTorus × UnitTorus) := ‖K z‖ * Real.exp (β * (dist z.1 z.2 / r))
  have hK : Continuous K := continuous_freeCorrectionKernel hm (pow_pos hr 2)
  have hQ : Continuous Q := hK.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  have hDom (z : UnitTorus × UnitTorus) : ‖K z‖ * Real.exp (-((-ψ) z.1 + ψ z.2)) ≤ Q z := by
    have h := hψ z.1 z.2
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
    rw [ContinuousMap.neg_apply, neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg]
    exact h
  obtain ⟨hRow,hCol⟩ := hSchur hr hr₁ hStep
  have h := norm_integral_torusKernel_weighted_pair_le_of_schur hK.measurable hQ.measurable
    (div_nonneg hC (sq_nonneg r)) (fun z => (Real.le_norm_self _).trans (hD z (mem_univ _)))
    (-ψ) ψ hDom hRow hCol u (W v)
  rw [← boundedIntegralKernelOperator_inner hK.measurable
    (tsum_nonneg fun k => (correctionSymbol_pos (pow_pos hr 2) (massiveFrequency_pos hm k)).le)
    (freeCorrectionKernel_norm_le hm (pow_pos hr 2)) u (W v),
    ← freeCorrection_eq_integralKernel hm (pow_pos hr 2)] at h
  have hW (a b : UnitTorusL2) : ⟪a,W b⟫_ℂ = ⟪W a,b⟫_ℂ :=
    torusMultiplication_symmetric _ (fun x => Complex.conj_ofReal (Real.exp (ψ x))) a b
  rw [← hW] at h
  have hInv : torusMultiplication (unitTorusExponentialWeight (-ψ)) (W v) = v := by
    change ((torusMultiplication (unitTorusExponentialWeight (-ψ))) *
      torusMultiplication (unitTorusExponentialWeight ψ)) v = v
    rw [torusMultiplication_mul_eq, unitTorusExponentialWeight_neg_mul_self]
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (1 : C(UnitTorus, ℂ)) v] with x hx
    simpa only [ContinuousMap.one_apply, one_mul] using hx
  rw [hInv] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ (C / r ^ 2) * ‖v‖ * ‖W u‖ at h
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq, pow_two, mul_right_comm (C / r ^ 2)] at h
  change ‖v‖ ≤ (C / r ^ 2) * ‖W u‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

theorem inner_freeCorrection_cutoff_commutator_integral {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (χ : C(UnitTorus, ℂ)) (hχ : ∀ x, conj (χ x) = χ x) (u v : UnitTorusL2) :
    let L := freeCorrection m τ hm hτ
    let S := torusMultiplication χ
    ⟪v,L (S u) - S (L u)⟫_ℂ =
      ∫ z : UnitTorus × UnitTorus, conj (v z.1) *
        (freeCorrectionKernel m τ z * (χ z.2 - χ z.1)) * u z.2
        ∂((volume : Measure UnitTorus).prod volume) := by
  intro L S
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let K := freeCorrectionKernel m τ
  have hK := measurable_freeCorrectionKernel hm hτ
  have hB := freeCorrectionKernel_norm_le hm hτ
  have hB₀ : 0 ≤ ∑' k : Grid 4, correctionSymbol τ (massiveFrequency m k) :=
    tsum_nonneg fun k => (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le
  rw [inner_sub_right, torusMultiplication_symmetric χ hχ]
  change ⟪v,L (S u)⟫_ℂ - ⟪S v,L u⟫_ℂ = _
  dsimp only [L]
  rw [freeCorrection_eq_integralKernel hm hτ, boundedIntegralKernelOperator_inner hK hB₀ hB,
    boundedIntegralKernelOperator_inner hK hB₀ hB, ← integral_sub
      (complexTorusKernelPair_integrable hK hB v (S u))
      (complexTorusKernelPair_integrable hK hB (S v) u)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (torusMultiplication_coe χ v),
    Measure.quasiMeasurePreserving_snd.ae (torusMultiplication_coe χ u)] with z hv hu
  change S v z.1 = χ z.1 * v z.1 at hv
  change S u z.2 = χ z.2 * u z.2 at hu
  change conj (v z.1) * K z * S u z.2 - conj (S v z.1) * K z * u z.2 = _
  rw [hv,hu,map_mul,hχ]
  dsimp only [K]
  ring

/-- The first commutator pairs only across points where the cutoff
values differ, and gains the exponential weights there. -/
theorem exists_norm_inner_freeCorrection_cutoff_commutator_le {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (χ : C(UnitTorus, ℂ)), (∀ x, conj (χ x) = χ x) → (∀ x, ‖χ x‖ ≤ 1) →
      ∀ (ψ θ : C(UnitTorus, ℝ)) (a : ℝ),
      (∀ x y, χ x ≠ χ y → a ≤ ψ x + θ y) → ∀ u v : UnitTorusL2,
      let L := freeCorrection m (r ^ 2) hm (pow_pos hr 2)
      let S := torusMultiplication χ
      ‖⟪v,L (S u) - S (L u)⟫_ℂ‖ ≤ (C / r ^ 2) * Real.exp (-a) *
        ‖torusMultiplication (unitTorusExponentialWeight ψ) v‖ *
        ‖torusMultiplication (unitTorusExponentialWeight θ) u‖ := by
  obtain ⟨β,C,hβ,hC,hSchur⟩ := exists_freeCorrectionKernel_exponential_schur_bound hm
  refine ⟨2 * C,by positivity,?_⟩
  intro r hr hr₁ hStep χ hReal hUnit ψ θ a hSep u v L S
  let K := freeCorrectionKernel m (r ^ 2)
  let K' (z : UnitTorus × UnitTorus) := K z * (χ z.2 - χ z.1)
  let Q (z : UnitTorus × UnitTorus) := (2 * Real.exp (-a)) *
    (‖K z‖ * Real.exp (β * (dist z.1 z.2 / r)))
  have hK : Continuous K := continuous_freeCorrectionKernel hm (pow_pos hr 2)
  have hK' : Continuous K' := hK.mul ((χ.continuous.comp continuous_snd).sub (χ.continuous.comp continuous_fst))
  have hQ : Continuous Q := continuous_const.mul (hK.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _))))
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  have hDom (z : UnitTorus × UnitTorus) : ‖K' z‖ * Real.exp (-(ψ z.1 + θ z.2)) ≤ Q z := by
    dsimp only [K',Q]
    by_cases h : χ z.1 = χ z.2
    · rw [h,sub_self,mul_zero,norm_zero,zero_mul]
      positivity
    have hDiff : ‖χ z.2 - χ z.1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hUnit z.1,hUnit z.2])
    have hExp : Real.exp (-(ψ z.1 + θ z.2)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr
      (neg_le_neg (hSep z.1 z.2 h))
    have hExp' : 1 ≤ Real.exp (β * (dist z.1 z.2 / r)) := Real.one_le_exp_iff.mpr (by positivity)
    rw [norm_mul, mul_assoc]
    calc
      _ ≤ ‖K z‖ * (2 * Real.exp (-a)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hDiff hExp (Real.exp_pos _).le (by norm_num)) (norm_nonneg _)
      _ ≤ (‖K z‖ * (2 * Real.exp (-a))) * Real.exp (β * (dist z.1 z.2 / r)) :=
        le_mul_of_one_le_right (by positivity) hExp'
      _ = _ := by ring
  have hFactor : (2 * Real.exp (-a)) * (C / r ^ 2) = (2 * C / r ^ 2) * Real.exp (-a) := by ring
  obtain ⟨hRow,hCol⟩ := hSchur hr hr₁ hStep
  have hRow' (x : UnitTorus) : (∫ y : UnitTorus, Q (x,y)) ≤ (2 * C / r ^ 2) * Real.exp (-a) := by
    dsimp only [Q,Prod.fst,Prod.snd]
    rw [integral_const_mul, ← hFactor]
    exact mul_le_mul_of_nonneg_left (hRow x) (by positivity)
  have hCol' (y : UnitTorus) : (∫ x : UnitTorus, Q (x,y)) ≤ (2 * C / r ^ 2) * Real.exp (-a) := by
    dsimp only [Q,Prod.fst,Prod.snd]
    rw [integral_const_mul, ← hFactor]
    exact mul_le_mul_of_nonneg_left (hCol y) (by positivity)
  rw [inner_freeCorrection_cutoff_commutator_integral hm (pow_pos hr 2) χ hReal u v]
  exact norm_integral_torusKernel_weighted_pair_le_of_schur hK'.measurable hQ.measurable
    (by positivity) (fun z => (Real.le_norm_self _).trans (hD z (mem_univ _))) ψ θ hDom hRow' hCol' u v

end FixedMass
