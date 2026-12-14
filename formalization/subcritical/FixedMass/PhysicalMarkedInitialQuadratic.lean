import FixedMass.PhysicalMarkedInitialKernel
import FixedMass.PhysicalMarkedInitialCutoffProbe

/-! The initial marked kernel after the identity and the two linear
cutoff terms has a genuinely quadratic local multiplier envelope. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem effectiveMarked_sub_identity_sub_linear_eq {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (A : UnitTorusOperator) (hUnit : IsUnit (1-A*cutoffGreen m τ hm hτ)) :
    let K := cutoffGreen m τ hm hτ
    let R := screenedInverse m τ hm hτ A
    effectiveMarked K A-1-A*K-K*A = A*R*A*K+K*A*R*A+A*(R*R)*A := by
  intro K R
  let B := Ring.inverse (1-A*K)
  have hl : (1-A*K)*B=1 := Ring.mul_inverse_cancel _ hUnit
  have hr : B*(1-A*K)=1 := Ring.inverse_mul_cancel _ hUnit
  have hAr : A*R = effectivePotential K A*K := by
    change A*(K*B)=(B*A)*K
    have h₀ : A*(K*B)=B-1 := by rw [← hl]; noncomm_ring
    have h₁ : (B*A)*K=B-1 := by rw [← hr]; noncomm_ring
    exact h₀.trans h₁.symm
  have hRa : R*A = K*effectivePotential K A := by change (K*B)*A=K*(B*A); rw [mul_assoc]
  have hV : effectivePotential K A = A+A*R*A := (screened_resolvent_algebra hl hr).2.2.2
  have hJ : effectiveMarked K A = (1+A*R)*(1+R*A) := by rw [effectiveMarked,← hAr,← hRa]
  have hL : A*R = A*K+A*R*A*K := hAr.trans (by rw [hV,add_mul])
  have hR : R*A = K*A+K*A*R*A := hRa.trans (by rw [hV]; noncomm_ring)
  calc
    _ = A*R+R*A+A*(R*R)*A-A*K-K*A := by rw [hJ]; noncomm_ring
    _ = (A*K+A*R*A*K)+R*A+A*(R*R)*A-A*K-K*A := congrArg (fun X => X+R*A+A*(R*R)*A-A*K-K*A) hL
    _ = (A*K+A*R*A*K)+(K*A+K*A*R*A)+A*(R*R)*A-A*K-K*A :=
      congrArg (fun X => (A*K+A*R*A*K)+X+A*(R*R)*A-A*K-K*A) hR
    _ = _ := by noncomm_ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem exists_smoothedMarked_sub_identity_sub_linear_le_of_two_local_bounds {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 → 2*((1+α)*r^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      ∀ (x y : UnitTorus) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∀ z, |U.value (ω,z)| ≤ a*Real.exp (γ*(dist z x/r))) →
      (∀ z, |U.value (ω,z)| ≤ b*Real.exp (γ*(dist z y/r))) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let A := U.operator ω
      r^4*‖physicalHeatSmoothedKernel ht (effectiveMarked K A-1-A*K-K*A) (x,y)‖ ≤
        C*(r^2*a)*(r^2*b)*Real.exp (-γ*(dist x y/r)) := by
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨D,hD,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα (show 0 ≤ 2*κ by positivity)
  obtain ⟨E,hE,hCut⟩ := exists_norm_weighted_cutoffGreen_physicalHeatVector_le hm hα (show 0 ≤ 2*κ by positivity)
  let γ := 2*κ/3
  let c := 2/δ
  let C := 2*c*D*E+(c*D)^2
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨C,γ,by dsimp only [C]; positivity,by dsimp only [γ]; positivity,?_⟩
  intro Ω _ r hr hr₁ hπ hTime U ω hGap x y a b ha hb hLocalX hLocalY K ht A
  let R := screenedInverse m (r^2) hm (pow_pos hr 2) A
  let T (u : UnitTorus) := screeningDistanceWeight u r κ
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T u))
  let W₂ (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight u r (2*κ)))
  let F (u : UnitTorus) := physicalHeatVector ht u
  let e := Real.exp (-γ*(dist x y/r))
  have he : 0 ≤ e := Real.exp_nonneg _
  have hTime₁ : 2*(α*r^2) ≤ 1 := by nlinarith only [hTime,sq_nonneg r]
  have hF (u : UnitTorus) : ‖W₂ u (F u)‖ ≤ D*r⁻¹^2 := by
    simpa only [F,W₂,restrictedTorusL2_univ] using hHeat hr hr₁ hTime₁ u univ MeasurableSet.univ
  have hFK (u : UnitTorus) : ‖W₂ u (K (F u))‖ ≤ E := hCut hr hr₁ hTime u
  have hA (u : UnitTorus) {q : ℝ} (hq : 0 ≤ q)
      (hLocal : ∀ z, |U.value (ω,z)| ≤ q*Real.exp (γ*(dist z u/r))) (f : UnitTorusL2) :
      ‖W u (A f)‖ ≤ q*‖W₂ u f‖ := by
    apply norm_weighted_screeningMultiplier_le U ω (T u) (screeningDistanceWeight u r (2*κ)) _ f
    intro z
    have h₀ : γ*(dist z u/r) ≤ T u z := by
      convert (screeningDistanceWeight_bounds u z hr hr₁ hκ.le).1 using 1
      dsimp only [γ]
      ring
    have h₁ : screeningDistanceWeight u r (2*κ) z = T u z+T u z := by
      change (2*κ/r)*_ = (κ/r)*_+(κ/r)*_
      ring
    rw [h₁,Real.exp_add]
    refine (mul_le_mul_of_nonneg_left ((hLocal z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr h₀) hq)) (Real.exp_nonneg _)).trans_eq ?_
    ring
  have hR (u : UnitTorus) (f : UnitTorusL2) : ‖W u (R f)‖ ≤ (c*r^2)*‖W u f‖ :=
    (hSolve hr hr₁ hπ U ω hGap u).2 f
  have hInner (f g : UnitTorusL2) : ‖⟪f,g⟫_ℂ‖ ≤ e*‖W x f‖*‖W y g‖ := by
    have h := norm_inner_radial_weight_le hr hr₁ hκ.le x y f g
    have hEq : -(κ/r)*(2*dist x y/3) = -γ*(dist x y/r) := by dsimp only [γ]; ring
    simpa only [hEq] using h
  let f₀ := D*r⁻¹^2
  let k := c*r^2
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have haF : ‖W x (A (F x))‖ ≤ a*f₀ := (hA x ha hLocalX _).trans (mul_le_mul_of_nonneg_left (hF x) ha)
  have hbF : ‖W y (A (F y))‖ ≤ b*f₀ := (hA y hb hLocalY _).trans (mul_le_mul_of_nonneg_left (hF y) hb)
  have haK : ‖W x (A (K (F x)))‖ ≤ a*E := (hA x ha hLocalX _).trans (mul_le_mul_of_nonneg_left (hFK x) ha)
  have hbK : ‖W y (A (K (F y)))‖ ≤ b*E := (hA y hb hLocalY _).trans (mul_le_mul_of_nonneg_left (hFK y) hb)
  have h₁ : ‖⟪A (F x),R (A (K (F y)))⟫_ℂ‖ ≤ e*(a*f₀)*(k*(b*E)) :=
    (hInner _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left haF he)
      ((hR y _).trans (mul_le_mul_of_nonneg_left hbK hk)) (norm_nonneg _) (by positivity))
  have h₂ : ‖⟪A (K (F x)),R (A (F y))⟫_ℂ‖ ≤ e*(a*E)*(k*(b*f₀)) :=
    (hInner _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left haK he)
      ((hR y _).trans (mul_le_mul_of_nonneg_left hbF hk)) (norm_nonneg _) (by positivity))
  have h₃ : ‖⟪A (F x),R (R (A (F y)))⟫_ℂ‖ ≤ e*(a*f₀)*(k*(k*(b*f₀))) :=
    (hInner _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left haF he)
      ((hR y _).trans (mul_le_mul_of_nonneg_left ((hR y _).trans (mul_le_mul_of_nonneg_left hbF hk)) hk))
      (norm_nonneg _) (by positivity))
  have hUnit : IsUnit (1-A*K) := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2)
    (div_pos hδ (pow_pos hr 2)) A (U.operator_inner_symmetric ω) hGap
  have hDiff : physicalHeatSmoothedKernel ht (effectiveMarked K A-1-A*K-K*A) (x,y) =
      ⟪A (F x),R (A (K (F y)))⟫_ℂ+⟪A (K (F x)),R (A (F y))⟫_ℂ+⟪A (F x),R (R (A (F y)))⟫_ℂ := by
    change ⟪F x,(effectiveMarked K A-1-A*K-K*A) (F y)⟫_ℂ = _
    rw [effectiveMarked_sub_identity_sub_linear_eq hm (pow_pos hr 2) A hUnit]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,inner_add_right,A]
    rw [← U.operator_inner_symmetric ω, ← cutoffGreen_inner_symmetric hm (pow_pos hr 2),
      ← U.operator_inner_symmetric ω, ← U.operator_inner_symmetric ω]
  rw [hDiff]
  have hN := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  refine (mul_le_mul_of_nonneg_left hN (pow_nonneg hr.le 4)).trans_eq ?_
  dsimp only [C,f₀,k,e]
  field_simp [hr.ne'] <;> ring

end FixedMass
