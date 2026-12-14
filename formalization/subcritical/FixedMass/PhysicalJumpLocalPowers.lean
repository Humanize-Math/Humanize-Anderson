import FixedMass.PhysicalJumpLocalInsertion

/-! A supported multiplier between screened-inverse powers. The two
screened potentials may differ outside the source cell. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem norm_weighted_operator_pow_le (W R : UnitTorusOperator) {a : ℝ} (ha : 0 ≤ a)
    (hR : ∀ f : UnitTorusL2, ‖W (R f)‖ ≤ a*‖W f‖) (n : ℕ) (f : UnitTorusL2) :
    ‖W ((R^n) f)‖ ≤ a^n*‖W f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' R,ContinuousLinearMap.mul_apply,pow_succ' a,mul_assoc]
    exact (hR _).trans (mul_le_mul_of_nonneg_left ih ha)

private theorem unitTorusOperator_pow_inner_symmetric (R : UnitTorusOperator)
    (hR : ∀ f g : UnitTorusL2, ⟪R f,g⟫_ℂ = ⟪f,R g⟫_ℂ) (n : ℕ) (f g : UnitTorusL2) :
    ⟪(R^n) f,g⟫_ℂ = ⟪f,(R^n) g⟫_ℂ := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ' R,ContinuousLinearMap.mul_apply]
    conv_rhs => rw [pow_succ R,ContinuousLinearMap.mul_apply]
    exact (hR _ _).trans (ih _ _)

theorem norm_inner_operatorPowers_sourceCell_le
    {Ω : Type*} [MeasurableSpace Ω] {r κ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hκ : 0 ≤ κ)
    (A : ScreeningPotentialSection Ω) (ω : Ω) (z x y : UnitTorus)
    (E : Set UnitTorus) (hE : MeasurableSet E) (hSub : E ⊆ Metric.closedBall z r)
    (hSupp : ∀ᵐ v ∂(volume : Measure UnitTorus), v ∉ E → A.value (ω,v) = 0)
    (R₀ R₁ : UnitTorusOperator) (hSym : ∀ f g : UnitTorusL2, ⟪R₁ f,g⟫_ℂ = ⟪f,R₁ g⟫_ℂ)
    {a : ℝ} (ha : 0 ≤ a) :
    let γ := 2*κ/3
    let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight u r κ))
    (∀ g : UnitTorusL2, ‖W y (R₀ g)‖ ≤ a*‖W y g‖) →
    (∀ f : UnitTorusL2, ‖W x (R₁ f)‖ ≤ a*‖W x f‖) →
    ∀ (j k : ℕ) (f g : UnitTorusL2),
    ‖⟪f,(R₁^j*A.operator ω*R₀^k) g⟫_ℂ‖ ≤ Real.exp (2*γ)*A.bound*a^(j+k)*
      Real.exp (-γ*((dist x z+dist y z)/r))*‖W x f‖*‖W y g‖ := by
  intro γ W hR₀ hR₁ j k f g
  change ‖⟪f,(R₁^j) (A.operator ω ((R₀^k) g))⟫_ℂ‖ ≤ _
  rw [← unitTorusOperator_pow_inner_symmetric R₁ hSym]
  have h₀ : ‖W y ((R₀^k) g)‖ ≤ a^k*‖W y g‖ :=
    norm_weighted_operator_pow_le (W y) R₀ ha hR₀ k g
  have h₁ : ‖W x ((R₁^j) f)‖ ≤ a^j*‖W x f‖ :=
    norm_weighted_operator_pow_le (W x) R₁ ha hR₁ j f
  let c := A.bound*Real.exp (2*γ)*Real.exp (-γ*((dist x z+dist y z)/r))
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg A.bound_nonneg (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hLoc : ‖⟪(R₁^j) f,A.operator ω ((R₀^k) g)⟫_ℂ‖ ≤ c*‖W x ((R₁^j) f)‖*‖W y ((R₀^k) g)‖ :=
    norm_inner_screeningMultiplier_le_radial_sourceCell A ω hr hr₁ hκ z x y E hE hSub hSupp ((R₁^j) f) ((R₀^k) g)
  calc
    _ ≤ c*‖W x ((R₁^j) f)‖*‖W y ((R₀^k) g)‖ := hLoc
    _ ≤ c*(a^j*‖W x f‖)*(a^k*‖W y g‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) h₀ (norm_nonneg _)
        (mul_nonneg hc (mul_nonneg (pow_nonneg ha _) (norm_nonneg _)))
    _ = _ := by dsimp only [c]; rw [pow_add]; ring

set_option maxHeartbeats 1300000 in
theorem exists_norm_inner_screenedInversePowers_sourceCell_le {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) :
    ∃ B γ κ : ℝ, 0 ≤ B ∧ 0 < γ ∧ 0 < κ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 →
      ∀ (U V A : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ (V.operator ω) →
      ∀ (z x y : UnitTorus) (E : Set UnitTorus), MeasurableSet E → E ⊆ Metric.closedBall z r →
      (∀ᵐ v ∂(volume : Measure UnitTorus), v ∉ E → A.value (ω,v) = 0) →
      let R₀ := screenedInverse m (r^2) hm (pow_pos hr 2) (U.operator ω)
      let R₁ := screenedInverse m (r^2) hm (pow_pos hr 2) (V.operator ω)
      let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight u r κ))
      ∀ (j k : ℕ) (f g : UnitTorusL2),
      ‖⟪f,(R₁^j*A.operator ω*R₀^k) g⟫_ℂ‖ ≤ B*A.bound*((2/δ)*r^2)^(j+k)*
        Real.exp (-γ*((dist x z+dist y z)/r))*‖W x f‖*‖W y g‖ := by
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ (zero_lt_one : (0:ℝ) < 1)
  let γ := 2*κ/3
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨Real.exp (2*γ),γ,κ,(Real.exp_pos _).le,hγ,hκ,?_⟩
  intro Ω _ r hr hr₁ hπ U V A ω hGap₀ hGap₁ z x y E hE hSub hSupp R₀ R₁ W j k f g
  have hτ : 0 < r^2 := pow_pos hr 2
  have hInv₁ := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ)
    (V.operator ω) (V.operator_inner_symmetric ω) hGap₁
  have hR₁ : IsDomainInverse (screenedOperator m (r^2) hm hτ (V.operator ω)) R₁ :=
    screenedInverse_isDomainInverse hm hτ hInv₁
  have hSym := domainInverse_inner_symmetric hR₁
    (screenedOperator_inner_symmetric hm hτ (V.operator ω) (V.operator_inner_symmetric ω))
  exact norm_inner_operatorPowers_sourceCell_le hr hr₁ hκ.le A ω z x y E hE hSub hSupp R₀ R₁ hSym
    (a := (2/δ)*r^2) (by positivity)
    (hSolve hr hr₁ hπ U ω hGap₀ y).2 (hSolve hr hr₁ hπ V ω hGap₁ x).2 j k f g

end FixedMass
