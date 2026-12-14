import FixedMass.RareRayleighSquare
import FixedMass.RareWeakLimitTesting

/-! Lower bound and norm recovery in the normalized rare Rayleigh
argument. The lower bound can use a bounded test chosen from the
comparison form, without an unbounded spectral truncation. -/

open Filter Function
open scoped InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rayleigh_comparison_sandwich_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M R : H →L[ℝ] H) (hMS : ∀ x y, ⟪M x,y⟫_ℝ = ⟪x,M y⟫_ℝ)
    (hM : ∀ x, 0 ≤ ⟪x,M x⟫_ℝ)
    (hForm : ∀ f, ⟪R f,M (R f)⟫_ℝ ≤ ⟪R f,f⟫_ℝ) (e : H) :
    ⟪M e,R (M e)⟫_ℝ ≤ ⟪e,M e⟫_ℝ := by
  let v := R (M e)
  have h := hM (e-v)
  simp only [map_sub,inner_sub_left,inner_sub_right] at h
  have hCross : ⟪e,M v⟫_ℝ = ⟪v,M e⟫_ℝ := by
    rw [← hMS e v]
    exact real_inner_comm _ _
  rw [hCross] at h
  have hv := hForm (M e)
  change ⟪v,M v⟫_ℝ ≤ ⟪v,M e⟫_ℝ at hv
  change ⟪M e,v⟫_ℝ ≤ ⟪e,M e⟫_ℝ
  rw [real_inner_comm v (M e)]
  linarith only [h,hv]

/-- Take the bounded test (phi=(L_eta-L_1+kappa I)e) in
the limiting, square-dropped Rayleigh inequality. The comparison
form bound then yields the required (kappa|e|^2) directly. -/
theorem rare_rayleigh_limit_energy_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Lη L₁ R Rₕ : H →L[ℝ] H) (e : H) {κ E : ℝ} (hκ : 0 ≤ κ)
    (hL : ∀ x y, ⟪(Lη-L₁) x,y⟫_ℝ = ⟪x,(Lη-L₁) y⟫_ℝ)
    (hLPos : ∀ x, 0 ≤ ⟪x,(Lη-L₁) x⟫_ℝ)
    (hInvDom : ∀ x, ⟪x,R x⟫_ℝ ≤ ⟪x,Rₕ x⟫_ℝ)
    (hForm : ∀ f, ⟪Rₕ f,(Lη-L₁+κ • (1 : H →L[ℝ] H)) (Rₕ f)⟫_ℝ ≤ ⟪Rₕ f,f⟫_ℝ)
    (hSquare : ∀ φ : H, 2 * ⟪e,φ⟫_ℝ - ⟪φ,R φ⟫_ℝ - ⟪e,(Lη-L₁) e⟫_ℝ ≤ E) :
    κ*‖e‖ ^ (2 : ℕ) ≤ E := by
  let M := Lη-L₁+κ • (1 : H →L[ℝ] H)
  have hM (x : H) : ⟪x,M x⟫_ℝ = ⟪x,(Lη-L₁) x⟫_ℝ + κ*‖x‖ ^ (2 : ℕ) := by
    simp only [M,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hMS (x y : H) : ⟪M x,y⟫_ℝ = ⟪x,M y⟫_ℝ := by
    simp only [M,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hL]
  have hMPos (x : H) : 0 ≤ ⟪x,M x⟫_ℝ := by
    rw [hM]
    exact add_nonneg (hLPos x) (mul_nonneg hκ (sq_nonneg _))
  have hBound := (hInvDom (M e)).trans (rayleigh_comparison_sandwich_le M Rₕ hMS hMPos hForm e)
  have hTest := hSquare (M e)
  linarith only [hBound,hTest,hM e]

/-- First three terms of the square with (phi=L_eta e) are
nonnegative after the weak limit. -/
theorem rare_rayleigh_correction_energy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Lη L₁ R Rₕ : H →L[ℝ] H) (e : H)
    (hL : ∀ x y, ⟪Lη x,y⟫_ℝ = ⟪x,Lη y⟫_ℝ)
    (hLPos : ∀ x, 0 ≤ ⟪x,Lη x⟫_ℝ)
    (hL₁Pos : ∀ x, 0 ≤ ⟪x,L₁ x⟫_ℝ)
    (hInvDom : ∀ x, ⟪x,R x⟫_ℝ ≤ ⟪x,Rₕ x⟫_ℝ)
    (hForm : ∀ f, ⟪Rₕ f,Lη (Rₕ f)⟫_ℝ ≤ ⟪Rₕ f,f⟫_ℝ) :
    0 ≤ 2*⟪e,Lη e⟫_ℝ-⟪Lη e,R (Lη e)⟫_ℝ-⟪e,(Lη-L₁) e⟫_ℝ := by
  have hBound := (hInvDom (Lη e)).trans (rayleigh_comparison_sandwich_le Lη Rₕ hL hLPos hForm e)
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  linarith only [hBound,hL₁Pos e]

theorem rare_normalizedRayleigh_contradiction {H : Type*} [NormedAddCommGroup H]
    (e : H) {κ δ μ J : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hμJ : μ ≤ J) (hBudget : 6*δ*J < κ)
    (hEnergy : κ*‖e‖ ^ (2 : ℕ) ≤ 6*δ) (hNorm : 1 = μ*‖e‖ ^ (2 : ℕ)) : False := by
  have hμ : 0 < μ := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖e‖)
    linarith only [hNorm,h']
  have h' := mul_le_mul_of_nonneg_left hEnergy hμ.le
  have h'' := mul_le_mul_of_nonneg_left hμJ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hδ)
  rw [show μ * (κ * ‖e‖ ^ (2 : ℕ)) = κ * (μ*‖e‖ ^ (2 : ℕ)) by ring,
    ← hNorm,mul_one,show μ*(6*δ) = 6*δ*μ by ring] at h'
  linarith only [h',h'',hBudget]

end FixedMass
