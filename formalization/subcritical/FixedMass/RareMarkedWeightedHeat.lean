import FixedMass.RareHeatCommutator

/-! Exponential weighted estimates for the terminal smoothing on the
physical unit torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem norm_terminalSmoothing_exponential_weight_le {α r β : ℝ}
    (hα : 0 < α) (hr : 0 < r) (ψ : C(UnitTorus,ℝ))
    (hψ : ∀ x y, ψ x-ψ y ≤ β*(dist x y/r)) (u : UnitTorusL2) :
    let M := torusMultiplication (unitTorusExponentialWeight ψ)
    let S := terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
    ‖M (S u)‖ ≤ (4*Real.exp (2*α*β^2))*‖M u‖ := by
  intro M S
  let t := α*r^2
  have ht : 0 < t := by dsimp [t]; positivity
  let K := physicalHeatKernelContinuous (L := 1) t ht
  let Q (z : UnitTorus × UnitTorus) := ‖K z‖ * Real.exp (β*(dist z.1 z.2/r))
  let C := 4*Real.exp (2*α*β^2)
  let v := M (S u)
  have hQ : Continuous Q := K.continuous.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  have hDom (z : UnitTorus × UnitTorus) : ‖K z‖ * Real.exp (-((-ψ) z.1+ψ z.2)) ≤ Q z := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
    rw [ContinuousMap.neg_apply,neg_add_rev,neg_neg,add_comm,← sub_eq_add_neg]
    exact hψ z.1 z.2
  obtain ⟨hRow,hCol⟩ := torusHeatKernel_exponential_schur (β := β) hα hr
  have h := norm_integral_torusKernel_weighted_pair_le_of_schur K.continuous.measurable hQ.measurable
    (by dsimp [C]; positivity : 0 ≤ C) (fun z => (Real.le_norm_self _).trans (hD z (mem_univ _)))
    (-ψ) ψ hDom hRow hCol u (M v)
  let B := torusHeatKernel_bounded (L := 1) ht
  change ‖∫ z : UnitTorus × UnitTorus, conj (M v z.1)*torusHeatKernel 1 t z*u z.2
    ∂((volume : Measure UnitTorus).prod volume)‖ ≤ _ at h
  rw [← boundedIntegralKernelOperator_inner
    (torusHeatKernel_measurable (L := 1) t) B.choose_spec.1 B.choose_spec.2 u (M v)] at h
  change ‖⟪M v,torusHeatIntegralOperator t ht u⟫_ℂ‖ ≤ _ at h
  rw [torusHeatIntegralOperator_eq_fourier,
    ← terminalSmoothing_eq_torusFourierHeat hα.le (pow_pos hr 2)] at h
  have hM (a b : UnitTorusL2) : ⟪M a,b⟫_ℂ = ⟪a,M b⟫_ℂ :=
    (torusMultiplication_symmetric _ (fun x => Complex.conj_ofReal (Real.exp (ψ x))) a b).symm
  rw [hM] at h
  have hInv : torusMultiplication (unitTorusExponentialWeight (-ψ)) (M v) = v := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (-ψ)) (M v),
      torusMultiplication_coe (unitTorusExponentialWeight ψ) v] with x h₁ h₂
    rw [h₁,h₂]
    change (Real.exp (-ψ x) : ℂ)*((Real.exp (ψ x) : ℂ)*v x) = _
    rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [hInv] at h
  change ‖⟪v,v⟫_ℂ‖ ≤ C*‖v‖*‖M u‖ at h
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_sq,pow_two,mul_right_comm C] at h
  change ‖v‖ ≤ C*‖M u‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    dsimp [C]
    positivity
  · exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

end FixedMass
