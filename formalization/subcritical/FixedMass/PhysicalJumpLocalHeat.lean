import FixedMass.PhysicalJumpLocalPowers
import FixedMass.PhysicalHeatDomainWeighted
import FixedMass.ScreeningCorrectionWeighted

/-! The screened source-cell insertion estimate on the actual
regularized free heat probes, including the unweighted probe errors. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitTorusOperator_norm_pow_le (R : UnitTorusOperator) (n : ℕ) :
    ‖R^n‖ ≤ ‖R‖^n := by
  induction n with
  | zero =>
    simpa only [pow_zero] using
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ UnitTorusL2‖ ≤ 1)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem norm_inner_le_of_probe_approximation
    (Q Wx Wy : UnitTorusOperator) (Gx Gy Fx Fy : UnitTorusL2) {a B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hQ : ‖Q‖ ≤ B)
    (hX : ‖Wx Fx‖ ≤ D*Real.exp a) (hY : ‖Wy Fy‖ ≤ D*Real.exp a)
    (hDX : ‖Gx-Fx‖ ≤ D*Real.exp (-a)) (hDY : ‖Gy-Fy‖ ≤ D*Real.exp (-a))
    (hGy : ‖Gy‖ ≤ D) (hFx : ‖Fx‖ ≤ D)
    (hLoc : ‖⟪Fx,Q Fy⟫_ℂ‖ ≤ B*Real.exp (-(3*a))*‖Wx Fx‖*‖Wy Fy‖) :
    ‖⟪Gx,Q Gy⟫_ℂ‖ ≤ 3*B*D^2*Real.exp (-a) := by
  have hEq : ⟪Gx,Q Gy⟫_ℂ = ⟪Gx-Fx,Q Gy⟫_ℂ+⟪Fx,Q (Gy-Fy)⟫_ℂ+⟪Fx,Q Fy⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  have hNear : ‖⟪Fx,Q Fy⟫_ℂ‖ ≤ B*D^2*Real.exp (-a) := by
    refine hLoc.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hY
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [show -(3*a) = -a + -a + -a by ring,Real.exp_add,Real.exp_add]
    have hCancel : Real.exp (-a)*Real.exp a = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    calc
      _ = B*D^2*Real.exp (-a)*(Real.exp (-a)*Real.exp a)^2 := by ring
      _ = _ := by rw [hCancel,one_pow,mul_one]
  have hL : ‖⟪Gx-Fx,Q Gy⟫_ℂ‖ ≤ B*D^2*Real.exp (-a) :=
    (norm_inner_unitTorusOperator_le Q _ _ hQ hDX hGy).trans_eq (by ring)
  have hR : ‖⟪Fx,Q (Gy-Fy)⟫_ℂ‖ ≤ B*D^2*Real.exp (-a) :=
    (norm_inner_unitTorusOperator_le Q _ _ hQ hFx hDY).trans_eq (by ring)
  rw [hEq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hL hR)) hNear).trans_eq ?_)
  ring

set_option maxHeartbeats 1300000 in
theorem exists_norm_heatProbe_screenedInversePowers_sourceCell_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (U V A : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ (V.operator ω) →
      ∀ (z x y : UnitTorus) (E : Set UnitTorus), MeasurableSet E → E ⊆ Metric.closedBall z r →
      (∀ᵐ v ∂(volume : Measure UnitTorus), v ∉ E → A.value (ω,v) = 0) →
      let R₀ := screenedInverse m (r^2) hm (pow_pos hr 2) (U.operator ω)
      let R₁ := screenedInverse m (r^2) hm (pow_pos hr 2) (V.operator ω)
      let G (u : UnitTorus) := regularizedFree m (r^2) hm (pow_pos hr 2)
        (physicalHeatDomain (mul_pos hα (sq_pos_of_pos hr)) u)
      ∀ j k : ℕ, ‖⟪G x,(R₁^j*A.operator ω*R₀^k) (G y)⟫_ℂ‖ ≤
        B*A.bound*((2/δ)*r^2)^(j+k)*r⁻¹^8*Real.exp (-γ*((dist x z+dist y z)/r)) := by
  obtain ⟨β,C,hβ,hC,hCorrection⟩ := exists_norm_freeCorrection_exponential_weight_le hm
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ hβ
  obtain ⟨D,hD,hProbe⟩ := exists_regularizedHeatDifference_estimates hm hα hκ.le hC
  let γ := 2*κ/3
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨3*Real.exp (2*γ)*D^2,γ/3,by positivity,by positivity,?_⟩
  intro Ω _ r hr hr₁ hπ hTime U V A ω hGap₀ hGap₁ z x y E hE hSub hSupp R₀ R₁ G j k
  let b := (2/δ)*r^2
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let a := (γ/3)*((dist x z+dist y z)/r)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let F (u : UnitTorus) := regularizedHeatDifference m (r^2) hm (pow_pos hr 2) ht
    (mul_pos ht (Real.exp_pos (-a))) u
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight u r κ))
  have hCorr (u : UnitTorus) (f : UnitTorusL2) :
      ‖W u (freeCorrection m (r^2) hm (pow_pos hr 2) f)‖ ≤ (C/r^2)*‖W u f‖ :=
    hCorrection hr hr₁ hπ (screeningDistanceWeight u r κ)
      (fun x y ↦ (le_abs_self _).trans ((hSolve hr hr₁ hπ U ω hGap₀ u).1 x y)) f
  have hX : ‖W x (F x)‖ ≤ D*r⁻¹^4*Real.exp a ∧ ‖G x-F x‖ ≤ D*r⁻¹^4*Real.exp (-a) ∧
      ‖G x‖ ≤ D*r⁻¹^4 ∧ ‖F x‖ ≤ D*r⁻¹^4 :=
    hProbe hr hr₁ hTime hCorr x a ha
  have hY : ‖W y (F y)‖ ≤ D*r⁻¹^4*Real.exp a ∧ ‖G y-F y‖ ≤ D*r⁻¹^4*Real.exp (-a) ∧
      ‖G y‖ ≤ D*r⁻¹^4 ∧ ‖F y‖ ≤ D*r⁻¹^4 :=
    hProbe hr hr₁ hTime hCorr y a ha
  let Q := R₁^j*A.operator ω*R₀^k
  let B := Real.exp (2*γ)*A.bound*b^(j+k)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.exp_nonneg _) A.bound_nonneg) (pow_nonneg hb _)
  have hτ : 0 < r^2 := pow_pos hr 2
  have hInv₁ := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ)
    (V.operator ω) (V.operator_inner_symmetric ω) hGap₁
  have hR₁Sym : ∀ f g : UnitTorusL2, ⟪R₁ f,g⟫_ℂ = ⟪f,R₁ g⟫_ℂ :=
    domainInverse_inner_symmetric (screenedInverse_isDomainInverse hm hτ hInv₁)
      (screenedOperator_inner_symmetric hm hτ (V.operator ω) (V.operator_inner_symmetric ω))
  have hBound (V' : ScreeningPotentialSection Ω) (hGap : physicalScreeningGapAt m hm hr δ (V'.operator ω)) :
      ‖screenedInverse m (r^2) hm hτ (V'.operator ω)‖ ≤ b := by
    refine (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ)
      (V'.operator ω) (V'.operator_inner_symmetric ω) hGap).2.trans ?_
    calc
      (δ/r^2)⁻¹ = (1/δ)*r^2 := by rw [inv_div,one_div,div_eq_mul_inv]; ring
      _ ≤ b := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hδ.le) (sq_nonneg _)
  have hQ : ‖Q‖ ≤ B := by
    have h₀ : ‖R₀^k‖ ≤ b^k :=
      (unitTorusOperator_norm_pow_le R₀ k).trans (pow_le_pow_left₀ (norm_nonneg _) (hBound U hGap₀) _)
    have h₁ : ‖R₁^j‖ ≤ b^j :=
      (unitTorusOperator_norm_pow_le R₁ j).trans (pow_le_pow_left₀ (norm_nonneg _) (hBound V hGap₁) _)
    change ‖R₁^j*A.operator ω*R₀^k‖ ≤ _
    refine ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) le_rfl (norm_nonneg _) (by positivity))).trans ?_
    refine (mul_le_mul (mul_le_mul h₁ (A.operator_norm_le ω) (norm_nonneg _) (pow_nonneg hb _))
      h₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hb _) A.bound_nonneg)).trans ?_
    have hExp : 1 ≤ Real.exp (2*γ) := Real.one_le_exp_iff.mpr (by positivity)
    have hAbound := A.bound_nonneg
    exact (le_mul_of_one_le_left (show 0 ≤ b^j*A.bound*b^k by positivity) hExp).trans_eq (by
      dsimp only [B]; rw [pow_add]; ring)
  have hLoc : ‖⟪F x,Q (F y)⟫_ℂ‖ ≤ B*Real.exp (-(3*a))*‖W x (F x)‖*‖W y (F y)‖ := by
    have hA : 3*a = γ*((dist x z+dist y z)/r) := by dsimp only [a]; ring
    rw [hA]
    simpa only [B,Q,W,γ,neg_mul] using
      norm_inner_operatorPowers_sourceCell_le hr hr₁ hκ.le A ω z x y E hE hSub hSupp R₀ R₁ hR₁Sym
        hb (hSolve hr hr₁ hπ U ω hGap₀ y).2 (hSolve hr hr₁ hπ V ω hGap₁ x).2 j k (F x) (F y)
  have hD₀ : 0 ≤ D*r⁻¹^4 := by positivity
  refine (norm_inner_le_of_probe_approximation Q (W x) (W y) (G x) (G y) (F x) (F y)
    hB hD₀ hQ hX.1 hY.1 hX.2.1 hY.2.1 hY.2.2.1 hX.2.2.2 hLoc).trans_eq ?_
  dsimp only [B,b,a]
  ring

end FixedMass
