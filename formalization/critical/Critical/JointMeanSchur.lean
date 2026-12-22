import Critical.JointMeanControl
import Critical.JointMeanInterpolation

/-! A Schur bound at half time and interpolation convert the integrated
first cumulant into a pointwise mean estimate on the whole arc. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point
open OffBall.Source Mass Mass.Force Trajectory.FirstContact.Contact.HeatBudget
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

private theorem schur_cost {w t C b A : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hc : 0 ≤ C) (ha : 0 ≤ A) (he : edgeBound b A) (U : UnitTorusOperator)
    (h : KernelCost ht w C b U) :
    w^2 * ‖torusFourierHeat t ht.le * U * torusFourierHeat t ht.le‖ ≤ C*A := by
  let K := physicalHeatSmoothedKernel ht U
  have hk : Continuous K := continuous_physicalHeatSmoothedKernel ht U
  obtain ⟨D,hD⟩ := (isCompact_range hk).isBounded.exists_norm_le
  have hd (z) : ‖K z‖ ≤ |D| := (hD _ (Set.mem_range_self z)).trans (le_abs_self D)
  have heq : torusFourierHeat t ht.le * U * torusFourierHeat t ht.le =
      (boundedIntegralKernelOperator hk.measurable (abs_nonneg D) hd : UnitTorusOperator) := by
    ext1 f
    apply Lp.ext
    exact (physicalHeatSmoothedKernel_is_integral_kernel ht U f).symm.trans
      (boundedIntegralKernelOperator_coe hk.measurable (abs_nonneg D) hd f).symm
  have hrow (x : UnitTorus) (F : UnitTorus → ℂ) (hf : Continuous F)
      (hs : ∀ y, w^6*‖F y‖ ≤ C*edge b w x y) :
      (∫ y, ‖F y‖) ≤ C*A/w^2 := by
    have hg : Continuous (edge b w x) := by unfold OffBall.Source.edge; fun_prop
    apply le_of_mul_le_mul_left _ (pow_pos hw 6)
    rw [← integral_const_mul]
    refine (integral_mono
      ((continuous_const.mul hf.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hs).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (he hw x) hc).trans_eq ?_
    field_simp
    ring
  rw [heq, ← le_div_iff₀' (sq_pos_of_pos hw)]
  refine norm_boundedIntegralKernelOperator_le_of_schur hk.measurable (abs_nonneg D) hd
    (by positivity) (fun x => hrow x _ (hk.comp (continuous_const.prodMk continuous_id)) (h x))
    (fun x => hrow x _ (hk.comp (continuous_id.prodMk continuous_const)) ?_)
  intro y
  simpa only [OffBall.Source.edge,dist_comm y x] using h y x

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  {μ : Measure Z} [IsProbabilityMeasure μ] {x C b A g : ℝ}

private theorem average_cost {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (U : UnitTorusOperator)
    (hU : ∀ f g, ⟪f,U g⟫_ℂ = ∫ z, ⟪f,V z g⟫_ℂ ∂μ)
    (h : ∀ z, KernelCost ht w C b (V z)) : KernelCost ht w C b U := by
  intro u v
  rw [← le_div_iff₀' (pow_pos hw 6),physicalHeatSmoothedKernel,hU]
  refine (norm_integral_le_of_norm_le (integrable_const (C*edge b w u v / w^6))
    (.of_forall fun z => (le_div_iff₀' (pow_pos hw 6)).mpr (h z u v))).trans_eq ?_
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem mean_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {V : Z → UnitTorusOperator} {x C b A g : ℝ}, Real.exp x ≤ 1 → 0 ≤ g → 0 ≤ C → 0 ≤ A →
      edgeBound b A → Controlled V → Force.Stationary μ V x →
      (∀ z, KernelCost (half_pos (peeling x)) (Real.exp x) C b (V z)) →
      (Real.exp x)^2 * (∫ z, ‖tensor (I := Fin 1) μ V x z‖) ≤ g^(63/32:ℝ) →
      ∀ u v : UnitTorus, |∫ z, eval (peeling x) (Real.exp x) u v (V z) ∂μ| ≤
        (1+dist u v / Real.exp x)^16 * (D*(1+C*A)*g^(567/512:ℝ)) := by
  obtain ⟨D,hD,h⟩ := kernel_bound
  refine ⟨D,hD,?_⟩
  intro V x C b A g hu hg hc ha he hv hs hf h₁ u v
  obtain ⟨U,hU,hb⟩ := hv.avg_bound μ hs
  have hw := Real.exp_pos x
  have h₂ := schur_cost (half_pos (peeling x)) hw hc ha he U
    (average_cost _ hw U hU hf)
  have h₃ := h (peeling x) hw hu rfl hg (mul_nonneg hc ha) U h₂
    ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans h₁) u v
  let f := physicalHeatVector (L:=1) (peeling x) u
  let k := physicalHeatVector (L:=1) (peeling x) v
  obtain ⟨M,hM⟩ := hv.measured f k
  have hi : Integrable (fun z => ⟪f,V z k⟫_ℂ) μ :=
    (integrable_const M).mono' hM.meas.aestronglyMeasurable (.of_forall hM.size)
  change |∫ z, (Real.exp x)^6*(1+dist u v/Real.exp x)^16*(⟪f,V z k⟫_ℂ).re ∂μ| ≤ _
  have hi' : (∫ z, (⟪f,V z k⟫_ℂ).re ∂μ) = (∫ z, ⟪f,V z k⟫_ℂ ∂μ).re := integral_re hi
  rw [integral_const_mul,hi',← hU,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (Real.exp x)^6*(1+dist u v/Real.exp x)^16),mul_comm ((Real.exp x)^6),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (Complex.abs_re_le_norm _) (by positivity)).trans h₃) (by positivity)

end Point
end Critical.Shield.Alarm

