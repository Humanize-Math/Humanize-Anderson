import FixedMass.PhysicalInitialWeightedKernel

/-! An initial multiplication kernel carries exponential off-diagonal
decay under a local exponential bound on its multiplier. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_weighted_physicalHeatMultiplier_le {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*(α*r^2) ≤ 1 →
      ∀ (v : C(UnitTorus, ℂ)) (x y : UnitTorus) {a : ℝ}, 0 ≤ a →
      (∀ z, ‖v z‖ ≤ a * Real.exp (γ*(dist z y/r))) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      r^4*‖physicalHeatSmoothedKernel ht (torusMultiplication v) (x,y)‖ ≤
        D*a*Real.exp (-(γ*(dist x y/r))) := by
  let κ := 3*γ/2
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  obtain ⟨C,hC,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα hκ
  obtain ⟨B,hB,hHeat'⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα
    (show 0 ≤ 2*κ by positivity)
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro r hr hr₁ ht₁ v x y a ha hv ht
  let T (u : UnitTorus) := screeningDistanceWeight u r κ
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T u))
  let F (u : UnitTorus) := physicalHeatVector ht u
  have hFx : ‖W x (F x)‖ ≤ C*r⁻¹^2 := by
    simpa only [W,T,F,restrictedTorusL2_univ] using hHeat hr hr₁ ht₁ x univ MeasurableSet.univ
  have hFy : ‖torusMultiplication (unitTorusExponentialWeight
        (screeningDistanceWeight y r (2*κ))) (F y)‖ ≤ B*r⁻¹^2 := by
    simpa only [F,restrictedTorusL2_univ] using hHeat' hr hr₁ ht₁ y univ MeasurableSet.univ
  have hM : ‖W y (torusMultiplication v (F y))‖ ≤ a*(B*r⁻¹^2) := by
    refine (show ‖W y (torusMultiplication v (F y))‖ ≤
      a*‖torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight y r (2*κ))) (F y)‖ from ?_).trans
      (mul_le_mul_of_nonneg_left hFy ha)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (T y)) (torusMultiplication v (F y)),
      torusMultiplication_coe (unitTorusExponentialWeight (screeningDistanceWeight y r (2*κ))) (F y),
      torusMultiplication_coe v (F y)] with z hW hT hV
    change ‖(W y (torusMultiplication v (F y))) z‖ ≤ _ * ‖_‖
    dsimp only [W]
    rw [hW,hT,hV,norm_mul,norm_mul,norm_mul]
    change ‖(Real.exp (T y z) : ℂ)‖ * (‖v z‖ * ‖(F y) z‖) ≤
      a * (‖(Real.exp (screeningDistanceWeight y r (2*κ) z) : ℂ)‖ * ‖(F y) z‖)
    simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h₀ : γ*(dist z y/r) ≤ T y z := by
      convert (screeningDistanceWeight_bounds y z hr hr₁ hκ).1 using 1
      dsimp only [κ]
      ring
    have h₁ : screeningDistanceWeight y r (2*κ) z = T y z + T y z := by
      change (2*κ/r)*_ = (κ/r)*_+(κ/r)*_
      ring
    have h : ‖v z‖ ≤ a * Real.exp (T y z) :=
      (hv z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) ha)
    rw [h₁,Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (Real.exp_nonneg _)).trans_eq (by ring)
  have h := norm_inner_radial_weight_le hr hr₁ hκ x y (F x) (torusMultiplication v (F y))
  change ‖physicalHeatSmoothedKernel ht (torusMultiplication v) (x,y)‖ ≤
    Real.exp (-(κ/r)*(2*dist x y/3))*‖W x (F x)‖*‖W y (torusMultiplication v (F y))‖ at h
  rw [show -(κ/r)*(2*dist x y/3) = -(γ*(dist x y/r)) by dsimp only [κ]; ring] at h
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hFx (Real.exp_nonneg _)) hM (norm_nonneg _) (by positivity)))
    (pow_nonneg hr.le _)).trans_eq ?_
  field_simp [hr.ne']
  ring

end FixedMass
