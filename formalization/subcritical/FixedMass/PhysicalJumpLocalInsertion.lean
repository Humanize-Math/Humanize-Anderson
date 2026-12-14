import FixedMass.PhysicalEffectiveDomainPairing
import FixedMass.PhysicalJumpFromGap

/-! Weighted deterministic estimate for a single actual screened
inverse insertion supported on a physical source cell. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem inner_screeningMultiplier_eq_restricted_of_support (U : ScreeningPotentialSection Ω)
    (ω : Ω) (E : Set UnitTorus) (hE : MeasurableSet E)
    (hU : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → U.value (ω,z) = 0)
    (f g : UnitTorusL2) :
    ⟪f,U.operator ω g⟫_ℂ = ⟪restrictedTorusL2 E hE f,U.operator ω (restrictedTorusL2 E hE g)⟫_ℂ := by
  have hr₁ : ⇑(restrictedTorusL2 E hE f) =ᵐ[(volume : Measure UnitTorus)] E.indicator f := MemLp.coeFn_toLp _
  have hr₂ : ⇑(restrictedTorusL2 E hE g) =ᵐ[(volume : Measure UnitTorus)] E.indicator g := MemLp.coeFn_toLp _
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr₁,hr₂,U.operator_coe ω g,U.operator_coe ω (restrictedTorusL2 E hE g),hU]
    with z hf hg h₁ h₂ hz
  rw [h₁,h₂,hf,hg]
  by_cases h : z ∈ E
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [hz h,Complex.ofReal_zero,zero_mul,zero_mul,inner_zero_right,inner_zero_right]

set_option maxHeartbeats 850000 in
theorem norm_inner_screeningMultiplier_le_radial_sourceCell
    (U : ScreeningPotentialSection Ω) (ω : Ω) {r κ : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hκ : 0 ≤ κ) (z x y : UnitTorus)
    (E : Set UnitTorus) (hE : MeasurableSet E) (hSub : E ⊆ Metric.closedBall z r)
    (hU : ∀ᵐ v ∂(volume : Measure UnitTorus), v ∉ E → U.value (ω,v) = 0)
    (f g : UnitTorusL2) :
    let γ := 2*κ/3
    let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight u r κ))
    ‖⟪f,U.operator ω g⟫_ℂ‖ ≤ U.bound*Real.exp (2*γ)*
      Real.exp (-γ*((dist x z+dist y z)/r))*‖W x f‖*‖W y g‖ := by
  intro γ W
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  let t (u : UnitTorus) := γ*(dist u z/r-1)
  have hWeight (u : UnitTorus) (v : UnitTorus) (hv : v ∈ E) :
      t u ≤ screeningDistanceWeight u r κ v := by
    have h₀ := Metric.mem_closedBall.1 (hSub hv)
    have h₁ : dist u z-r ≤ dist v u := by linarith only [h₀,dist_triangle u v z,dist_comm u v]
    have h₂ : dist u z/r-1 ≤ dist v u/r := by
      calc
        _ = (dist u z-r)/r := by rw [sub_div,div_self hr.ne']
        _ ≤ _ := div_le_div_of_nonneg_right h₁ hr.le
    refine (mul_le_mul_of_nonneg_left h₂ hγ).trans ?_
    convert (screeningDistanceWeight_bounds u v hr hr₁ hκ).1 using 1
    dsimp only [γ]
    ring
  have hf : ‖restrictedTorusL2 E hE f‖ ≤ Real.exp (-(t x))*‖W x f‖ :=
    norm_restricted_le_of_exponentialWeight _ hE (hWeight x) f
  have hg : ‖restrictedTorusL2 E hE g‖ ≤ Real.exp (-(t y))*‖W y g‖ :=
    norm_restricted_le_of_exponentialWeight _ hE (hWeight y) g
  rw [inner_screeningMultiplier_eq_restricted_of_support U ω E hE hU]
  refine (norm_inner_unitTorusOperator_le (U.operator ω) _ _ (U.operator_norm_le ω) hf hg).trans_eq ?_
  rw [show -(t x) = γ-γ*(dist x z/r) by dsimp only [t]; ring,
    show -(t y) = γ-γ*(dist y z/r) by dsimp only [t]; ring]
  rw [show 2*γ = γ+γ by ring,show -γ*((dist x z+dist y z)/r) =
    -(γ*(dist x z/r)) + -(γ*(dist y z/r)) by rw [add_div]; ring]
  simp only [sub_eq_add_neg,Real.exp_add]
  ring

set_option maxHeartbeats 1300000 in
theorem exists_norm_inner_screenedInverse_jump_sourceCell_le {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) :
    ∃ B γ κ : ℝ, 0 ≤ B ∧ 0 < γ ∧ 0 < κ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 →
      ∀ (U A : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ ((U.subtractScaled A 1).operator ω) →
      ∀ (z x y : UnitTorus) (E : Set UnitTorus), MeasurableSet E → E ⊆ Metric.closedBall z r →
      (∀ᵐ v ∂(volume : Measure UnitTorus), v ∉ E → A.value (ω,v) = 0) →
      let R₀ := screenedInverse m (r^2) hm (pow_pos hr 2) (U.operator ω)
      let R₁ := screenedInverse m (r^2) hm (pow_pos hr 2) ((U.subtractScaled A 1).operator ω)
      let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight u r κ))
      ∀ f g : UnitTorusL2,
      ‖⟪f,(R₁-R₀) g⟫_ℂ‖ ≤ B*A.bound*r^4*
        Real.exp (-γ*((dist x z+dist y z)/r))*‖W x f‖*‖W y g‖ := by
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ (zero_lt_one : (0:ℝ) < 1)
  let γ := 2*κ/3
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨(2/δ)^2*Real.exp (2*γ),γ,κ,by positivity,hγ,hκ,?_⟩
  intro Ω _ r hr hr₁ hπ U A ω hGap₀ hGap₁ z x y E hE hSub hSupp R₀ R₁ W f g
  let V := U.subtractScaled A 1
  have hτ : 0 < r^2 := pow_pos hr 2
  have hInv₀ := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ)
    (U.operator ω) (U.operator_inner_symmetric ω) hGap₀
  have hInv₁ := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ)
    (V.operator ω) (V.operator_inner_symmetric ω) hGap₁
  have hR₀ : IsDomainInverse (screenedOperator m (r^2) hm hτ (U.operator ω)) R₀ :=
    screenedInverse_isDomainInverse hm hτ hInv₀
  have hR₁ : IsDomainInverse (screenedOperator m (r^2) hm hτ (V.operator ω)) R₁ :=
    screenedInverse_isDomainInverse hm hτ hInv₁
  have hV : V.operator ω = U.operator ω-A.operator ω := by
    rw [ScreeningPotentialSection.subtractScaled_operator,one_smul]
  have hD : R₁-R₀ = -(R₁*A.operator ω*R₀) := by
    have h := screenedInverse_modification hm hτ (U.operator ω) (A.operator ω) hR₀
      (show IsDomainInverse (screenedOperator m (r^2) hm hτ (U.operator ω-A.operator ω))
        (screenedInverse m (r^2) hm hτ (U.operator ω-A.operator ω)) from by rwa [← hV])
    rw [← hV] at h
    exact h
  have hSym := domainInverse_inner_symmetric hR₁
    (screenedOperator_inner_symmetric hm hτ (V.operator ω) (V.operator_inner_symmetric ω))
  rw [hD]
  change ‖⟪f,-R₁ (A.operator ω (R₀ g))⟫_ℂ‖ ≤ _
  rw [inner_neg_right,norm_neg,← hSym]
  have h₀ : ‖W y (R₀ g)‖ ≤ ((2/δ)*r^2)*‖W y g‖ :=
    (hSolve hr hr₁ hπ U ω hGap₀ y).2 g
  have h₁ : ‖W x (R₁ f)‖ ≤ ((2/δ)*r^2)*‖W x f‖ :=
    (hSolve hr hr₁ hπ V ω hGap₁ x).2 f
  have hLoc := norm_inner_screeningMultiplier_le_radial_sourceCell
    A ω hr hr₁ hκ.le z x y E hE hSub hSupp (R₁ f) (R₀ g)
  let c := A.bound*Real.exp (2*γ)*Real.exp (-γ*((dist x z+dist y z)/r))
  let b := (2/δ)*r^2
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg A.bound_nonneg (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hLoc' : ‖⟪R₁ f,A.operator ω (R₀ g)⟫_ℂ‖ ≤ c*‖W x (R₁ f)‖*‖W y (R₀ g)‖ := hLoc
  calc
    _ ≤ c*‖W x (R₁ f)‖*‖W y (R₀ g)‖ := hLoc'
    _ ≤ c*(b*‖W x f‖)*(b*‖W y g‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) h₀ (norm_nonneg _)
        (mul_nonneg hc (mul_nonneg hb (norm_nonneg _)))
    _ = _ := by dsimp only [c,b]; ring

end FixedMass
