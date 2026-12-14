import FixedMass.PhysicalMarkedMixedBudget
import FixedMass.CumulantClockDecayIntegral

/-! Sizes of the current-radius terms entering the marked mixed defect,
and the observation-radius bound on their integrated contribution. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

theorem markedMixedSourceEnvelope_le {m A Γ g r R s : ℝ} (hm : 0 ≤ m)
    (hA : 1 ≤ A) (hΓ : 1 ≤ Γ) (hg : 0 ≤ g) (hg' : g ≤ 1) (hr : 0 ≤ r) (hrR : r ≤ R)
    {Q₁ Q₂ M₂ M₃ Y Z j b db dj : ℝ}
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hj : 0 ≤ j) (hb : 0 ≤ b) (hdb : 0 ≤ db) (hdj : 0 ≤ dj)
    (hQ₁' : Q₁ ≤ A*Γ*g^2) (hQ₂' : Q₂ ≤ A*Γ*g^2) (hM₂' : M₂ ≤ A*Γ*g^2) (hM₃' : M₃ ≤ A*Γ*g^3)
    (hY' : Y ≤ A*Γ*g^2) (hZ' : Z ≤ A*Γ*(g^2*Real.exp (-s)+g^4))
    (hj' : j ≤ A) (hb' : b ≤ A*g^2) (hdb' : db ≤ A*Γ*g^3) (hdj' : dj ≤ A*Γ*g^2) :
    (M₃+Q₁*M₂+Q₂*Y+j*Z)+(m*r^2*b*j+db*j+b*dj) ≤
      (8+m)*A^2*(Γ^2*(g^3+g^2*Real.exp (-s))+g^2*R^2) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hE := Real.exp_nonneg (-s)
  have hg₄ : g^4 ≤ g^3 := by
    calc
      g^4 = g^3*g := by ring
      _ ≤ g^3*1 := mul_le_mul_of_nonneg_left hg' (pow_nonneg hg _)
      _ = _ := mul_one _
  have hΓ₂ : Γ ≤ Γ^2 := by nlinarith only [mul_nonneg hΓ₀ (sub_nonneg.mpr hΓ)]
  have hA₂ : A ≤ A^2 := by nlinarith only [mul_nonneg hA₀ (sub_nonneg.mpr hA)]
  have hT : 0 ≤ A^2*Γ^2 := by positivity
  have hG : A^2*Γ^2*g^4 ≤ A^2*Γ^2*g^3 := mul_le_mul_of_nonneg_left hg₄ hT
  have hZ₀ : A^2*Γ*(g^2*Real.exp (-s)+g^4) ≤ A^2*Γ^2*(g^2*Real.exp (-s)+g^3) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ₂ (sq_nonneg _)) (add_le_add_left hg₄ _)
      (by positivity) (by positivity)
  have h₁ := mul_le_mul hQ₁' hM₂' hM₂ (by positivity : 0 ≤ A*Γ*g^2)
  have h₂ := mul_le_mul hQ₂' hY' hY (by positivity : 0 ≤ A*Γ*g^2)
  have h₃ := (mul_le_mul hj' hZ' hZ hA₀).trans (show A*(A*Γ*(g^2*Real.exp (-s)+g^4)) ≤ _ by
    convert hZ₀ using 1 <;> ring)
  have h₄ : m*r^2*b*j ≤ m*R^2*(A*g^2)*A := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrR 2) hm)
      hb' hb (by positivity)) hj' hj (by positivity)
  have h₅ := mul_le_mul hdb' hj' hj (by positivity : 0 ≤ A*Γ*g^3)
  have h₆ := mul_le_mul hb' hdj' hdj (by positivity : 0 ≤ A*g^2)
  have hAΓ : A*Γ ≤ A^2*Γ^2 := mul_le_mul hA₂ hΓ₂ hΓ₀ (sq_nonneg _)
  have hAΓ' : A^2*Γ ≤ A^2*Γ^2 := mul_le_mul_of_nonneg_left hΓ₂ (sq_nonneg _)
  have h₇ := mul_le_mul_of_nonneg_right hAΓ (pow_nonneg hg 3)
  have h₈ := mul_le_mul_of_nonneg_right hAΓ' (pow_nonneg hg 3)
  have h₉ := mul_le_mul_of_nonneg_right hAΓ' (pow_nonneg hg 4)
  have h₁₀ := mul_nonneg (show 0 ≤ 2+m by positivity) (show 0 ≤ A^2*Γ^2*(g^3+g^2*Real.exp (-s)) by positivity)
  have h₁₁ := mul_nonneg (show 0 ≤ (8:ℝ) by norm_num) (show 0 ≤ A^2*g^2*R^2 by positivity)
  have h₁₂ : 0 ≤ 5*A^2*Γ^2*g^2*Real.exp (-s) := by positivity
  linarith only [hM₃',h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,hG]

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedRemainder_clockEnvelope_of_orders {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {t m A Γ g r R s : ℝ} (ht : 0 < t) (hm : 0 ≤ m)
    (hA : 1 ≤ A) (hΓ : 1 ≤ Γ) (hg : 0 ≤ g) (hg' : g ≤ 1) (hr : 0 < r) (hrR : r ≤ R)
    (V J : Ω → UnitTorusOperator) (b j db dj : ℂ)
    (hjEq : j = ∫ ω,kernelPair (J ω) (torusOperatorMode 1 (0:Grid 4)) (torusOperatorMode 1 (0:Grid 4)) ∂μ)
    (hQ₁ : physicalArityProfile μ ht V r 8 1 ≤ ENNReal.ofReal (A*Γ*g^2))
    (hQ₂ : physicalArityProfile μ ht V r 8 2 ≤ ENNReal.ofReal (A*Γ*g^2))
    (hM₂ : physicalMarkedArityProfile μ ht V J r 8 2 ≤ ENNReal.ofReal (A*Γ*g^2))
    (hM₃ : physicalMarkedArityProfile μ ht V J r 8 3 ≤ ENNReal.ofReal (A*Γ*g^3))
    (hY : scaledCumulantNorm 0 r (removeCumulantDiagonal t
      (physicalRelativeCumulant μ ht (fun _ : Fin 1 => J) physicalMeanEndpointOrder)) ≤ A*Γ*g^2)
    (hZ : ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
      (physicalRelativeCumulant μ ht (fun _ : Fin 2 => V) coarseCovarianceOrder)) ≤ A*Γ*(g^2*Real.exp (-s)+g^4))
    (hj : ‖j‖ ≤ A) (hb : ‖b‖ ≤ A*g^2) (hdb : ‖db‖ ≤ A*Γ*g^3) (hdj : ‖dj‖ ≤ A*Γ*g^2) :
    ∃ X : ℝ, 0 ≤ X ∧ physicalMarkedMixedRemainderBudget μ ht (r := r) V J ≤ ENNReal.ofReal X ∧
      X+(m*r^2*‖b‖*‖j‖+‖db‖*‖j‖+‖b‖*‖dj‖) ≤
        (8+m)*A^2*(Γ^2*(g^3+g^2*Real.exp (-s))+g^2*R^2) := by
  let q := A*Γ*g^2
  let M := A*Γ*g^3
  let Z := A*Γ*(g^2*Real.exp (-s)+g^4)
  have hAn : 0 ≤ A := zero_le_one.trans hA
  have hΓn : 0 ≤ Γ := zero_le_one.trans hΓ
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hZn : 0 ≤ Z := by dsimp only [Z]; positivity
  let X := M+q*q+q*q+‖j‖*Z
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  refine ⟨X,hX,?_,?_⟩
  · exact physicalMarkedMixedRemainderBudget_le_of_profiles μ ht hr V J hq hM hq hq hq hZn (norm_nonneg j)
      hM₂ hM₃ hQ₁ hQ₂ hY hZ (by rw [← hjEq])
  · exact markedMixedSourceEnvelope_le hm hA hΓ hg hg' hr.le hrR hq hq hq hM hq hZn (norm_nonneg j)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hj hb hdb hdj

theorem integral_clock_exp_affine_le {s : ℝ} (hs : 0 ≤ s) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ u in (0:ℝ)..s,Real.exp (-2*(s-u))*(A+B*Real.exp (-u))) ≤ A/2+B*Real.exp (-s) := by
  let F (u : ℝ) := A*Real.exp (-2*(s-u))
  let G (u : ℝ) := (B*Real.exp (-s))*Real.exp (-(1:ℝ)*(s-u))
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hEq (u : ℝ) : Real.exp (-2*(s-u))*(A+B*Real.exp (-u)) = F u+G u := by
    dsimp only [F,G]
    rw [mul_add,mul_comm (Real.exp _) A,← mul_assoc,mul_comm (Real.exp _) B,mul_assoc,← Real.exp_add,
      mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hBound (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D) :
      (∫ u in (0:ℝ)..s,D*Real.exp (-c*(s-u))) ≤ D/c := by
    have h := lintegral_Ioc_clock_exp_le hs (le_refl s) hc hD
    let f (u : ℝ) := D*Real.exp (-c*(s-u))
    have hf : Continuous f := by dsimp only [f]; fun_prop
    have hi : IntegrableOn f (Ioc 0 s) := (hf.intervalIntegrable (μ := volume) 0 s).1
    have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] f := .of_forall fun _ => mul_nonneg hD (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hp,← intervalIntegral.integral_of_le hs] at h
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hD hc.le)).mp h
  simp_rw [hEq]
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  exact add_le_add (hBound 2 A (by norm_num) hA)
    ((hBound 1 (B*Real.exp (-s)) zero_lt_one (mul_nonneg hB (Real.exp_nonneg _))).trans_eq (div_one _))

end FixedMass
