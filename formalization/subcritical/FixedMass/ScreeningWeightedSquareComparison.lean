import FixedMass.PhysicalHeatKernelUniformComparison

/-! Weighted local comparison of squared screened resolvents. Unlike
the cube version, the sources can fill the whole cutoff plateau. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2200000

universe u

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

theorem exists_screened_potential_comparison_weighted_square_and_freeCorrection {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) :
    ∃ B γ κ C : ℝ, 0 ≤ B ∧ 0 < γ ∧ 0 < κ ∧ γ = κ/(48*Real.pi) ∧ 0 ≤ C ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
        ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
        physicalScreeningGapAt m hm hr δ (U.operator sample) → ∀ (x : UnitTorus) (u : UnitTorusL2),
        let W := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
        ‖W (freeCorrection m (r ^ 2) hm (pow_pos hr 2) u)‖ ≤ (C / r ^ 2) * ‖W u‖) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω]
      {r R : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → r ≤ R / (32 * Real.pi) →
      ∀ (z x y : UnitTorus),
      dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ (U V : ScreeningPotentialSection Ω) (sample sample' : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      physicalScreeningGapAt m hm hr δ (V.operator sample') →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∈ Metric.closedBall z R →
        V.value (sample',t) = U.value (sample,t)) →
      ∀ f g : UnitTorusL2,
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → f t = 0) →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → g t = 0) →
      let S := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
      let T := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (V.operator sample')
      let Wp := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight y r κ))
      let Wq := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
      ‖⟪g,S (S f) - T (T f)⟫_ℂ‖ ≤ B * r^4*Real.exp (-γ*(R/r))*‖Wp f‖*‖Wq g‖ := by
  obtain ⟨A,γ,κ,C,hA,hγ,hκ,hγκ,hC,hCorr,hComp⟩ :=
    exists_screened_potential_comparison_weighted_and_freeCorrection hm hδ
  let j := 2/δ
  let B := 2*(A*j+j^2)
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  refine ⟨B,γ,κ,C,by dsimp only [B]; positivity,hγ,hκ,hγκ,hC,hCorr,?_⟩
  intro Ω _ r R hr hr₁ hπr hScale z x y hx hy U V ω η hGapU hGapV hAgree f g hf hg S T Wp Wq
  let E := Metric.closedBall z (R/(8*Real.pi))
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  let a := γ*(R/r)
  let f₁ := restrictedTorusL2 E hE (S f)
  let f₂ := restrictedTorusL2 Eᶜ hE.compl (S f)
  let g₁ := restrictedTorusL2 E hE (T g)
  let g₂ := restrictedTorusL2 Eᶜ hE.compl (T g)
  let F := ‖Wp f‖
  let G := ‖Wq g‖
  have hF : 0 ≤ F := norm_nonneg _
  have hG : 0 ≤ G := norm_nonneg _
  have hR : 0 < R := (div_pos_iff_of_pos_right (by positivity : 0 < 32*Real.pi)).mp (hr.trans_le hScale)
  have hComparison := hComp hr hr₁ hπr hScale z x y hx hy U V ω η hGapU hGapV hAgree
  have hBasic := hComparison f g hf hg
  have hSf : ‖Wp (S f)‖ ≤ j*r^2*F := hBasic.1 f
  have hTg : ‖Wq (T g)‖ ≤ j*r^2*G := hBasic.2.1 g
  have hFW : ‖Wp f₁‖ ≤ j*r^2*F := (norm_weighted_restrictedTorusL2_le _ E hE _).trans hSf
  have hGW : ‖Wq g₁‖ ≤ j*r^2*G := (norm_weighted_restrictedTorusL2_le _ E hE _).trans hTg
  have hFarPoint (c t : UnitTorus) (hc : dist c z ≤ R/(32*Real.pi)) (ht : t ∈ Eᶜ) :
      a ≤ screeningDistanceWeight c r κ t := by
    have ht' : R/(8*Real.pi) < dist t z :=
      lt_of_not_ge (fun h ↦ ht (Metric.mem_closedBall.mpr h))
    have hNear : R/(32*Real.pi) ≤ dist t c := by
      rw [show R/(8*Real.pi) = 4*(R/(32*Real.pi)) by ring] at ht'
      linarith only [dist_triangle t c z,ht',hc,show 0 ≤ R/(32*Real.pi) by positivity]
    have hL : a ≤ (κ/r)*(2*dist t c/3) := by
      dsimp only [a]
      rw [hγκ]
      convert (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNear
        (show (0 : ℝ) ≤ 2/3 by norm_num)) (div_nonneg hκ.le hr.le)) using 1 <;> ring
    exact hL.trans (screeningDistanceWeight_bounds c t hr hr₁ hκ.le).1
  have hF₂ : ‖f₂‖ ≤ Real.exp (-a)*(j*r^2*F) :=
    (norm_restricted_le_of_exponentialWeight _ hE.compl (hFarPoint y · hy) (S f)).trans
      (mul_le_mul_of_nonneg_left hSf (Real.exp_pos _).le)
  have hG₂ : ‖g₂‖ ≤ Real.exp (-a)*(j*r^2*G) :=
    (norm_restricted_le_of_exponentialWeight _ hE.compl (hFarPoint x · hx) (T g)).trans
      (mul_le_mul_of_nonneg_left hTg (Real.exp_pos _).le)
  have hc : 0 < δ/r^2 := div_pos hδ (pow_pos hr 2)
  have hS := screenedInverse_of_positive_gap hm (pow_pos hr 2) hc (U.operator ω)
    (U.operator_inner_symmetric ω) hGapU
  have hT := screenedInverse_of_positive_gap hm (pow_pos hr 2) hc (V.operator η)
    (V.operator_inner_symmetric η) hGapV
  have hAdj (u v : UnitTorusL2) : ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ :=
    domainInverse_inner_symmetric hT.1 (screenedOperator_inner_symmetric hm (pow_pos hr 2)
      (V.operator η) (V.operator_inner_symmetric η)) u v
  let Q := S-T
  have hQ : ‖Q‖ ≤ j*r^2 := ((norm_sub_le _ _).trans (add_le_add hS.2 hT.2)).trans_eq (by
    dsimp only [j]
    simp only [inv_div]
    ring)
  have hF₀ : ‖f‖ ≤ F := norm_le_radially_weighted hr hr₁ hκ.le y f
  have hG₀ : ‖g‖ ≤ G := norm_le_radially_weighted hr hr₁ hκ.le x g
  let Z := r^4*Real.exp (-a)*F*G
  let l := A*r^2*Real.exp (-a)
  have hl : 0 ≤ l := mul_nonneg (mul_nonneg hA (sq_nonneg r)) (Real.exp_pos _).le
  have hNear₁ : ‖⟪g,Q f₁⟫_ℂ‖ ≤ A*j*Z := by
    have h : ‖⟪g,Q f₁⟫_ℂ‖ ≤ l*‖Wp f₁‖*G := by
      simpa only [l,a,neg_mul] using (hComparison f₁ g (restrict_supported E hE (S f)) hg).2.2
    refine h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hFW hl) hG).trans_eq ?_)
    dsimp only [Z,l]
    ring
  have hNear₂ : ‖⟪g₁,Q f⟫_ℂ‖ ≤ A*j*Z := by
    have h : ‖⟪g₁,Q f⟫_ℂ‖ ≤ l*F*‖Wq g₁‖ := by
      simpa only [l,a,neg_mul] using (hComparison f g₁ hf (restrict_supported E hE (T g))).2.2
    refine h.trans ((mul_le_mul_of_nonneg_left hGW (mul_nonneg hl hF)).trans_eq ?_)
    dsimp only [Z,l]
    ring
  have hFar₁ : ‖⟪g,Q f₂⟫_ℂ‖ ≤ j^2*Z :=
    (norm_inner_unitTorusOperator_le Q _ _ hQ hG₀ hF₂).trans_eq (by dsimp only [Z]; ring)
  have hFar₂ : ‖⟪g₂,Q f⟫_ℂ‖ ≤ j^2*Z :=
    (norm_inner_unitTorusOperator_le Q _ _ hQ hG₂ hF₀).trans_eq (by dsimp only [Z]; ring)
  have hEq : ⟪g,S (S f)-T (T f)⟫_ℂ =
      (⟪g,Q f₁⟫_ℂ+⟪g,Q f₂⟫_ℂ)+(⟪g₁,Q f⟫_ℂ+⟪g₂,Q f⟫_ℂ) := by
    have hSplit : S (S f)-T (T f) = Q (S f) + T (Q f) := by
      simp only [Q,ContinuousLinearMap.sub_apply,map_sub]
      abel
    rw [hSplit,inner_add_right,← hAdj g,
      show ⟪g,Q (S f)⟫_ℂ = _ from by
        rw [← restrict_add_compl E hE (S f),map_add,inner_add_right],
      show ⟪T g,Q f⟫_ℂ = _ from by
        rw [← restrict_add_compl E hE (T g),inner_add_left]]
  rw [hEq,neg_mul]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hNear₁ hFar₁))
    ((norm_add_le _ _).trans (add_le_add hNear₂ hFar₂)))).trans_eq (by dsimp only [B,Z]; ring)

end FixedMass
