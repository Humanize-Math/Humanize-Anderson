import FixedMass.PhysicalInitialWeightedKernel
import FixedMass.PhysicalInitialSlotExpansion

/-! The initial marked kernel minus its deterministic identity has a
local linear and quadratic multiplier envelope. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_smoothedMarked_sub_identity_le_of_two_local_bounds {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (x y : UnitTorus) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∀ z, |U.value (ω,z)| ≤ a*Real.exp (γ*(dist z x/r))) →
      (∀ z, |U.value (ω,z)| ≤ b*Real.exp (γ*(dist z y/r))) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let J := effectiveMarked K (U.operator ω)
      r^4*‖physicalHeatSmoothedKernel ht (J-1) (x,y)‖ ≤
        C*(r^2*a+r^2*b+(r^2*a)*(r^2*b))*Real.exp (-γ*(dist x y/r)) := by
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨D,hD,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα (show 0 ≤ 2*κ by positivity)
  obtain ⟨E,hE,hHeat₁⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα hκ.le
  let γ := 2*κ/3
  let c := 2/δ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let C := (c*D*E)+(c*D)^2
  refine ⟨C,γ,by dsimp only [C]; positivity,by dsimp only [γ]; positivity,?_⟩
  intro Ω _ r hr hr₁ hπ hTime U ω hGap x y a b ha hb hLocalX hLocalY K ht J
  let A := U.operator ω
  let R := screenedInverse m (r^2) hm (pow_pos hr 2) A
  let T (u : UnitTorus) := screeningDistanceWeight u r κ
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T u))
  let F (u : UnitTorus) := physicalHeatVector ht u
  let e := Real.exp (-γ*(dist x y/r))
  have he : 0 ≤ e := Real.exp_nonneg _
  have hF (u : UnitTorus) : ‖torusMultiplication (unitTorusExponentialWeight
      (screeningDistanceWeight u r (2*κ))) (F u)‖ ≤ D*r⁻¹^2 := by
    simpa only [F,restrictedTorusL2_univ] using hHeat hr hr₁ hTime u univ MeasurableSet.univ
  have hF₁ (u : UnitTorus) : ‖W u (F u)‖ ≤ E*r⁻¹^2 := by
    simpa only [F,W,T,restrictedTorusL2_univ] using hHeat₁ hr hr₁ hTime u univ MeasurableSet.univ
  have hWU (u : UnitTorus) {q : ℝ} (hq : 0 ≤ q)
      (hLocal : ∀ z, |U.value (ω,z)| ≤ q*Real.exp (γ*(dist z u/r))) :
      ‖W u (A (F u))‖ ≤ q*(D*r⁻¹^2) := by
    refine (norm_weighted_screeningMultiplier_le U ω (T u) (screeningDistanceWeight u r (2*κ)) ?_
      (F u)).trans (mul_le_mul_of_nonneg_left (hF u) hq)
    intro z
    have h₀ : γ*(dist z u/r) ≤ T u z := by
      convert (screeningDistanceWeight_bounds u z hr hr₁ hκ.le).1 using 1
      dsimp only [γ]
      ring
    have h₁ : screeningDistanceWeight u r (2*κ) z = T u z+T u z := by
      change (2*κ/r)*_ = (κ/r)*_+(κ/r)*_
      ring
    rw [h₁,Real.exp_add]
    calc
      _ ≤ Real.exp (T u z)*(q*Real.exp (γ*(dist z u/r))) :=
        mul_le_mul_of_nonneg_left (hLocal z) (Real.exp_nonneg _)
      _ ≤ Real.exp (T u z)*(q*Real.exp (T u z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) hq) (Real.exp_nonneg _)
      _ = _ := by ring
  have hR (u : UnitTorus) (f : UnitTorusL2) : ‖W u (R f)‖ ≤ (c*r^2)*‖W u f‖ :=
    (hSolve hr hr₁ hπ U ω hGap u).2 f
  have hInner (f g : UnitTorusL2) : ‖⟪f,g⟫_ℂ‖ ≤ e*‖W x f‖*‖W y g‖ := by
    have h := norm_inner_radial_weight_le hr hr₁ hκ.le x y f g
    have hEq : -(κ/r)*(2*dist x y/3) = -γ*(dist x y/r) := by dsimp only [γ]; ring
    simpa only [hEq] using h
  let f₀ := D*r⁻¹^2
  let f₁ := E*r⁻¹^2
  let k := c*r^2
  have hK : 0 ≤ k := by dsimp only [k]; positivity
  have h₁ : ‖⟪A (F x),R (F y)⟫_ℂ‖ ≤ e*(a*f₀)*(k*f₁) :=
    (hInner _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hWU x ha hLocalX) he)
      ((hR y _).trans (mul_le_mul_of_nonneg_left (hF₁ y) hK)) (norm_nonneg _) (by positivity))
  have h₂ : ‖⟪F x,R (A (F y))⟫_ℂ‖ ≤ e*f₁*(k*(b*f₀)) :=
    (hInner _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hF₁ x) he)
      ((hR y _).trans (mul_le_mul_of_nonneg_left (hWU y hb hLocalY) hK)) (norm_nonneg _) (by positivity))
  have h₃ : ‖⟪A (F x),R (R (A (F y)))⟫_ℂ‖ ≤ e*(a*f₀)*(k*(k*(b*f₀))) :=
    (hInner _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hWU x ha hLocalX) he)
      ((hR y _).trans (mul_le_mul_of_nonneg_left
        ((hR y _).trans (mul_le_mul_of_nonneg_left (hWU y hb hLocalY) hK)) hK)) (norm_nonneg _) (by positivity))
  have hJ : J = (1+A*R)*(1+R*A) := (effective_fields_eq_of_screenedInverse hm (pow_pos hr 2)
    (screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) (div_pos hδ (pow_pos hr 2))
      A (U.operator_inner_symmetric ω) hGap)).2
  have hId : J-1 = A*R+R*A+A*(R*R)*A := by rw [hJ]; noncomm_ring
  have hDiff : physicalHeatSmoothedKernel ht (J-1) (x,y) =
      ⟪A (F x),R (F y)⟫_ℂ+⟪F x,R (A (F y))⟫_ℂ+⟪A (F x),R (R (A (F y)))⟫_ℂ := by
    change ⟪F x, (J-1) (F y)⟫_ℂ = _
    rw [hId]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,inner_add_right,A]
    rw [← U.operator_inner_symmetric ω,← U.operator_inner_symmetric ω]
  rw [hDiff]
  have hN := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  refine (mul_le_mul_of_nonneg_left hN (pow_nonneg hr.le 4)).trans ?_
  calc
    _ = ((c*D*E)*(r^2*a)+(c*D*E)*(r^2*b)+(c*D)^2*((r^2*a)*(r^2*b)))*e := by
      dsimp only [f₀,f₁,k]
      field_simp [hr.ne'] <;> ring
    _ ≤ _ := by
      have hLeft : c*D*E ≤ C := le_add_of_nonneg_right (sq_nonneg _)
      have hRight : (c*D)^2 ≤ C := le_add_of_nonneg_left (by positivity)
      rw [mul_add,mul_add]
      exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hLeft (by positivity))
        (mul_le_mul_of_nonneg_right hLeft (by positivity)))
        (mul_le_mul_of_nonneg_right hRight (by positivity))) he

end FixedMass
