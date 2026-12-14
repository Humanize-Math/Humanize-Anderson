import FixedMass.ScreeningWeightedSquareComparison

/-! Uniform comparison of the true heat-smoothed effective kernel.
The gap controls the screened inverse. Moving the two free generators
onto the heat probes removes the need to bound the potential at the
current scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000

private theorem restrict_add_compl (E : Set UnitTorus) (hE : MeasurableSet E)
    (u : UnitTorusL2) : restrictedTorusL2 E hE u + restrictedTorusL2 Eᶜ hE.compl u = u := by
  have h₁ : ⇑(restrictedTorusL2 E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u :=
    MemLp.coeFn_toLp _
  have h₂ : ⇑(restrictedTorusL2 Eᶜ hE.compl u) =ᵐ[(volume : Measure UnitTorus)] Eᶜ.indicator u :=
    MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [h₁,h₂,Lp.coeFn_add (restrictedTorusL2 E hE u)
    (restrictedTorusL2 Eᶜ hE.compl u)] with y h h' ha
  rw [ha,Pi.add_apply,h,h']
  by_cases k : y ∈ E <;> simp [k]

private theorem restrict_supported (E : Set UnitTorus) (hE : MeasurableSet E) (u : UnitTorusL2) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ E → restrictedTorusL2 E hE u y = 0 := by
  have h : ⇑(restrictedTorusL2 E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u :=
    MemLp.coeFn_toLp _
  filter_upwards [h] with y hy hn
  rw [hy,indicator_of_not_mem hn]

private theorem norm_restrict_le_self (E : Set UnitTorus) (hE : MeasurableSet E)
    (u : UnitTorusL2) : ‖restrictedTorusL2 E hE u‖ ≤ ‖u‖ := by
  have h : ⇑(restrictedTorusL2 E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u :=
    MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h] with y hy
  by_cases k : y ∈ E <;> simp [hy,k]

theorem exists_physicalHeatSmoothedMarkedKernel_comparison_uniform {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r R : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      r ≤ R / (32 * Real.pi) →
      ∀ (z x y : UnitTorus),
      dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ (U V : ScreeningPotentialSection Ω) (ω η : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ (V.operator η) →
      (∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall z R →
        V.value (η,w) = U.value (ω,w)) →
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      ‖physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)) (x,y) -
        physicalHeatSmoothedKernel ht (effectiveMarked K (V.operator η)) (x,y)‖ ≤
        C * r⁻¹ ^ 4 * Real.exp (-γ * (R / r)) := by
  obtain ⟨B,γ₀,κ,C,hB,hγ₀,hκ,hγκ,hC,hCorr,hCompare⟩ :=
    exists_screened_potential_comparison_weighted_square_and_freeCorrection hm hδ
  obtain ⟨D,hD,hProbe⟩ := exists_regularizedHeatDifference_estimates hm hα hκ.le hC
  let γ := γ₀/4
  let C₀ := B*D^2 + 8/δ^2*D^2
  refine ⟨C₀,γ,by dsimp only [C₀]; positivity,by dsimp only [γ]; positivity,?_⟩
  intro Ω _ r R hr hr₁ hπr hTime hScale z x y hx hy U V ω η hGapU hGapV hAgree K ht
  have hτ : 0 < r ^ 2 := pow_pos hr 2
  have hR : 0 < R := (div_pos_iff_of_pos_right (by positivity : 0 < 32 * Real.pi)).mp
    (hr.trans_le hScale)
  let a := γ * (R / r)
  have ha : 0 ≤ a := by dsimp only [a,γ]; positivity
  have hHa : 4*a = γ₀ * (R/r) := by dsimp only [a,γ]; ring
  let E := Metric.closedBall z (R / (8 * Real.pi))
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  let H (w : UnitTorus) := physicalHeatDomain ht w
  let G (w : UnitTorus) := regularizedFree m (r ^ 2) hm hτ (H w)
  let F (w : UnitTorus) := regularizedHeatDifference m (r ^ 2) hm hτ ht
    (mul_pos ht (Real.exp_pos (-a))) w
  let L (w : UnitTorus) := restrictedTorusL2 E hE (F w)
  let W (w : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight w r κ))
  have hFG (w : UnitTorus) : ‖W w (F w)‖ ≤ D * r⁻¹ ^ 4 * Real.exp a ∧
      ‖G w - F w‖ ≤ D * r⁻¹ ^ 4 * Real.exp (-a) ∧
      ‖G w‖ ≤ D * r⁻¹ ^ 4 ∧ ‖F w‖ ≤ D * r⁻¹ ^ 4 :=
    hProbe hr hr₁ hTime (hCorr hr hr₁ hπr U ω hGapU) w a ha
  have hL₁ (w : UnitTorus) : ‖W w (L w)‖ ≤ D * r⁻¹ ^ 4 * Real.exp a :=
    (norm_weighted_restrictedTorusL2_le _ E hE _).trans (hFG w).1
  have hL₂ (w : UnitTorus) : ‖L w‖ ≤ D * r⁻¹ ^ 4 :=
    (norm_restrict_le_self E hE _).trans (hFG w).2.2.2
  have hTail (w : UnitTorus) (hw : dist w z ≤ R / (32 * Real.pi)) :
      ‖F w - L w‖ ≤ D * r⁻¹ ^ 4 * Real.exp (-a) := by
    rw [show F w - L w = restrictedTorusL2 Eᶜ hE.compl (F w) from
      sub_eq_of_eq_add' (restrict_add_compl E hE (F w)).symm]
    have hFar (v : UnitTorus) (hv : v ∈ Eᶜ) : 2*a ≤ screeningDistanceWeight w r κ v := by
      have h₀ : R / (8 * Real.pi) < dist v z :=
        lt_of_not_ge (fun h ↦ hv (Metric.mem_closedBall.mpr h))
      have hNear : R / (32 * Real.pi) ≤ dist v w := by
        rw [show R / (8 * Real.pi) = 4 * (R / (32 * Real.pi)) by ring] at h₀
        linarith only [h₀,hw,dist_triangle v w z,show 0 ≤ R / (32 * Real.pi) by positivity]
      have h₁ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hNear (show (0 : ℝ) ≤ 2/3 by norm_num))
        (div_nonneg hκ.le hr.le)
      have h₂ : 4*a ≤ (κ/r) * (2*dist v w/3) := by
        rw [hHa,hγκ]
        convert h₁ using 1 <;> ring
      exact (show 2*a ≤ 4*a by linarith only [ha]).trans
        (h₂.trans (screeningDistanceWeight_bounds w v hr hr₁ hκ.le).1)
    refine (norm_restricted_le_of_exponentialWeight _ hE.compl hFar (F w)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hFG w).1 (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hGL (w : UnitTorus) (hw : dist w z ≤ R / (32 * Real.pi)) :
      ‖G w - L w‖ ≤ 2*D * r⁻¹ ^ 4 * Real.exp (-a) := by
    rw [← sub_add_sub_cancel (G w) (F w) (L w)]
    exact ((norm_add_le _ _).trans (add_le_add (hFG w).2.1 (hTail w hw))).trans_eq (by ring)
  let S := screenedInverse m (r ^ 2) hm hτ (U.operator ω)
  let T := screenedInverse m (r ^ 2) hm hτ (V.operator η)
  let Q := S*S - T*T
  have hc : 0 < δ/r^2 := div_pos hδ hτ
  have hSInv := screenedInverse_of_positive_gap hm hτ hc (U.operator ω)
    (U.operator_inner_symmetric ω) hGapU
  have hTInv := screenedInverse_of_positive_gap hm hτ hc (V.operator η)
    (V.operator_inner_symmetric η) hGapV
  have hNormQ : ‖Q‖ ≤ (2/δ^2)*r^4 := by
    have hS : ‖S‖ ≤ r^2/δ := by simpa only [inv_div] using hSInv.2
    have hT : ‖T‖ ≤ r^2/δ := by simpa only [inv_div] using hTInv.2
    have hSS := (norm_mul_le S S).trans
      (mul_le_mul hS hS (norm_nonneg S) (by positivity))
    have hTT := (norm_mul_le T T).trans
      (mul_le_mul hT hT (norm_nonneg T) (by positivity))
    exact ((norm_sub_le _ _).trans (add_le_add hSS hTT)).trans_eq (by
      simp only [div_eq_mul_inv,inv_pow]
      ring)
  have hNear : ‖⟪L x,Q (L y)⟫_ℂ‖ ≤ (B*D^2) * r⁻¹ ^ 4 * Real.exp (-a) := by
    have h := hCompare hr hr₁ hπr hScale z x y hx hy U V ω η hGapU hGapV hAgree
      (L y) (L x) (restrict_supported E hE _) (restrict_supported E hE _)
    change ‖⟪L x,S (S (L y))-T (T (L y))⟫_ℂ‖ ≤ B*r^4*Real.exp (-γ₀*(R/r))*‖W y (L y)‖*‖W x (L x)‖ at h
    rw [neg_mul,← hHa] at h
    change ‖⟪L x,S (S (L y))-T (T (L y))⟫_ℂ‖ ≤ _
    refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hL₁ y) (by positivity)) (hL₁ x)
      (norm_nonneg _) (by positivity)).trans ?_)
    calc
      _ = (B*D^2)*r⁻¹^4 * Real.exp (-(2*a)) := by
        rw [show -(2*a) = -(4*a)+a+a by ring,Real.exp_add,Real.exp_add]
        field_simp [hr.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha])) (by positivity)
  have hFarL : ‖⟪G x - L x, Q (G y)⟫_ℂ‖ ≤ (4/δ^2*D^2)*r⁻¹ ^ 4 * Real.exp (-a) :=
    (norm_inner_unitTorusOperator_le Q _ _ hNormQ (hGL x hx) (hFG y).2.2.1).trans_eq
      (by field_simp [hr.ne'] <;> ring)
  have hFarR : ‖⟪L x, Q (G y - L y)⟫_ℂ‖ ≤ (4/δ^2*D^2)*r⁻¹ ^ 4 * Real.exp (-a) :=
    (norm_inner_unitTorusOperator_le Q _ _ hNormQ (hL₂ x) (hGL y hy)).trans_eq
      (by field_simp [hr.ne'] <;> ring)
  have hU₀ := screenedFactor_isUnit_of_positive_gap hm hτ hc (U.operator ω)
    (U.operator_inner_symmetric ω) hGapU
  have hV₀ := screenedFactor_isUnit_of_positive_gap hm hτ hc (V.operator η)
    (V.operator_inner_symmetric η) hGapV
  have hPair : ⟪G x,Q (G y)⟫_ℂ =
      (⟪L x,Q (L y)⟫_ℂ + ⟪G x - L x,Q (G y)⟫_ℂ) + ⟪L x,Q (G y - L y)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  change ‖⟪(H x : UnitTorusL2), effectiveMarked K (U.operator ω) (H y : UnitTorusL2)⟫_ℂ -
      ⟪(H x : UnitTorusL2), effectiveMarked K (V.operator η) (H y : UnitTorusL2)⟫_ℂ‖ ≤ _
  rw [effectiveMarked_inner_eq_regularizedFree_pair hm hτ hU₀ (U.operator_inner_symmetric ω) (H x) (H y),
    effectiveMarked_inner_eq_regularizedFree_pair hm hτ hV₀ (V.operator_inner_symmetric η) (H x) (H y)]
  change ‖⟪S (G x),S (G y)⟫_ℂ - ⟪T (G x),T (G y)⟫_ℂ‖ ≤ _
  rw [domainInverse_inner_symmetric hSInv.1
    (screenedOperator_inner_symmetric hm hτ (U.operator ω) (U.operator_inner_symmetric ω)),
    domainInverse_inner_symmetric hTInv.1
    (screenedOperator_inner_symmetric hm hτ (V.operator η) (V.operator_inner_symmetric η)),
    ← inner_sub_right]
  change ‖⟪G x,Q (G y)⟫_ℂ‖ ≤ C₀ * r⁻¹ ^ 4 * Real.exp (-γ * (R/r))
  rw [neg_mul]
  change ‖⟪G x,Q (G y)⟫_ℂ‖ ≤ C₀ * r⁻¹ ^ 4 * Real.exp (-a)
  rw [hPair]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hNear hFarL)) hFarR)).trans_eq (by dsimp only [C₀]; ring)

end FixedMass
