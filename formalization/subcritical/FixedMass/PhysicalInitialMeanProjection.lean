import FixedMass.PhysicalInitialMeanShape
import FixedMass.PhysicalMeanDiagonalProjection

/-! The initial integrated mean with its diagonal heat mass removed,
as used by the mean-shape hierarchy. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_initialMean_remove_diagonal_le (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      let r := c*ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let F (y : UnitTorus) : ℂ :=
        ∫ ω, physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (0,y) ∂P
      r^2*(∫ y, uvScaledRelativeWeight r 8 y *
        ‖F y - (∫ z, F z) * (compactTorusHeat4 1 ((α*r^2)+(α*r^2)) y : ℂ)‖) ≤
        C * (coupling strength ε + r^2 * |counterterm|)^2 := by
  obtain ⟨D,hD,hQMean⟩ := φ.exists_initialQuadraticMean_weighted hm hδ hδsmall hα hc
  obtain ⟨J,hJ,hHeat⟩ := compactTorusHeat4_scaled_weighted 8
  obtain ⟨S,γ,hS,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm
    (show 0 < 3*δ by positivity) hα
  let A := 1+J*(1+Real.sqrt (2*α))^8
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  intro Ω _ P _ W B ε strength counterterm hB hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime r U K ht F
  have hr : 0 < r := mul_pos hc hε
  let t := α*r^2
  have ht₂ : 0 < t+t := add_pos ht ht
  have hTime₂ : 2*t ≤ 1 := by
    change 2*(α*(c*ε)^2) ≤ 1
    linarith only [hTime]
  let V (ω : Ω) := effectivePotential K (U.operator ω)
  let M (ω : Ω) := U.operator ω
  let K₀ := compactTorusHeat4 1 (t+t)
  let X (y : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (0,y)
  let Y (y : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (M ω) (0,y)
  let G (y : UnitTorus) := ∫ ω, X y ω-Y y ω ∂P
  let w := uvScaledRelativeWeight r 8 (L := 1)
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  let a (q : UnitTorus × Ω) : (UnitTorus × UnitTorus) × Ω := ((0,q.1),q.2)
  have ha : Measurable a := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hX : Measurable (uncurry X) := by
    change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1) ∘ a)
    exact (measurable_physicalHeatKernelField ht V hV).comp ha
  have hY : Measurable (uncurry Y) := by
    change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (M z.2) z.1) ∘ a)
    exact (measurable_physicalHeatKernelField ht M U.operator_measurable).comp ha
  have hGap (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hXb (y : UnitTorus) (ω : Ω) : ‖X y ω‖ ≤ S*r⁻¹^6 := by
    refine (hDecay hr hr₁ hπ hTime U ω (hGap ω) 0 y).trans ?_
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
        (div_nonneg dist_nonneg hr.le)))
  obtain ⟨T,hT,hKBound⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hYb (y : UnitTorus) (ω : Ω) : ‖Y y ω‖ ≤ T*U.bound :=
    (hKBound (M ω) (0,y)).trans (mul_le_mul_of_nonneg_left (U.operator_norm_le ω) hT)
  have hXi (y : UnitTorus) : Integrable (X y) P :=
    (integrable_const (S*r⁻¹^6)).mono' (hX.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hXb y))
  have hYi (y : UnitTorus) : Integrable (Y y) P :=
    (integrable_const (T*U.bound)).mono' (hY.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hYb y))
  have hGm : Measurable G := (hX.sub hY).stronglyMeasurable.integral_prod_right'.measurable
  have hGi : Integrable G := by
    refine (integrable_const (S*r⁻¹^6+T*U.bound)).mono' hGm.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    exact (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦
      (norm_sub_le (X y ω) (Y y ω)).trans (add_le_add (hXb y ω) (hYb y ω)))).trans_eq (by simp)
  have hF (y : UnitTorus) : F y = (-counterterm : ℂ)*K₀ y+G y := by
    have hYeq (ω : Ω) : Y y ω =
        physicalHeatSmoothedKernel ht (initialEffectivePotential B strength ε counterterm (φ.sample W ε ω)) (0,y) :=
      congrArg (fun A : UnitTorusOperator ↦ physicalHeatSmoothedKernel ht A (0,y))
        (clampedScreeningInitial_operator_eq hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω)
    have h : (∫ ω, Y y ω ∂P) = ((-counterterm * compactTorusHeat4 1 (t+t) (0-y) : ℝ) : ℂ) := by
      simp_rw [hYeq]
      exact integral_initialMultiplicationSmoothedKernel_eq_diagonal φ W hB hε ht strength counterterm 0 y
    change (∫ ω, X y ω ∂P) = _
    dsimp only [G,K₀]
    rw [integral_sub (hXi y) (hYi y),h,zero_sub,compactTorusHeat4_even]
    push_cast
    ring
  have hWm : Measurable w := (uvScaledRelativeWeight_continuous r 8 1).measurable
  have hw (y : UnitTorus) : 0 ≤ w y := zero_le_one.trans (uvScaledRelativeWeight_one_le hr 8 y)
  have hQ := hQMean W hB hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime₂
  change ENNReal.ofReal (r^2)*(∫⁻ y : UnitTorus, ENNReal.ofReal (w y)*‖G y‖ₑ) ≤ _ at hQ
  have hWQ : r^2*(∫ y, w y*‖G y‖) ≤ D*(coupling strength ε+r^2 * |counterterm|)^2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (fun y ↦ mul_nonneg (hw y) (norm_nonneg _)))
      (hWm.mul hGm.norm).aestronglyMeasurable]
    calc
      _ = (ENNReal.ofReal (r^2)*(∫⁻ y : UnitTorus, ENNReal.ofReal (w y*‖G y‖))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]
      _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) (by
        simpa only [ENNReal.ofReal_mul (hw _),ofReal_norm_eq_enorm] using hQ)
  have hWeight : 1+∫ y, w y*K₀ y ≤ A := by
    have hSq : Real.sqrt (t+t)/r = Real.sqrt (2*α) := by
      rw [show t+t = (2*α)*r^2 by dsimp only [t]; ring,Real.sqrt_mul (by positivity),
        Real.sqrt_sq hr.le,mul_div_cancel_right₀ _ hr.ne']
    apply add_le_add_left
    simpa only [w,K₀,hSq] using (hHeat hr ht₂)
  have hBound := relativeMean_remove_diagonal_le hr ht₂ 8 hGi (-counterterm : ℂ) hF
  change r^2*(∫ y, w y*‖F y-(∫ z,F z)*(K₀ y : ℂ)‖) ≤ _
  calc
    _ ≤ r^2*((1+∫ y, w y*K₀ y)*(∫ y, w y*‖G y‖)) :=
      mul_le_mul_of_nonneg_left hBound (sq_nonneg r)
    _ ≤ r^2*(A*(∫ y, w y*‖G y‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hWeight (integral_nonneg (fun y ↦ mul_nonneg (hw y) (norm_nonneg _)))) (sq_nonneg r)
    _ = A*(r^2*(∫ y, w y*‖G y‖)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hWQ hA).trans_eq (by ring)

end FixedMass
