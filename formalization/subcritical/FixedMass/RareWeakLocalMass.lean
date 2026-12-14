import FixedMass.RareTightHeat
import FixedMass.RareL2ExponentialTail

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem rareL2Cutoff_norm_sq {E : Set (Coordinates 4)} (hE : MeasurableSet E) (u : EuclideanRealL2) :
    ‖rareL2Cutoff hE u‖^2 = ∫ x in E, (u x)^2 := by
  rw [← rareL2_integral_sq,← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [rareL2Cutoff_coe hE u] with x hx
  rw [hx]
  by_cases h : x ∈ E
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_not_mem h,indicator_of_not_mem h,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem rare_localMass_le_of_weak_convergence
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → EuclideanRealL2} {f : EuclideanRealL2}
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n ↦ ⟪q,u n⟫_ℝ) l (𝓝 ⟪q,f⟫_ℝ))
    {E : Set (Coordinates 4)} (hE : MeasurableSet E) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᶠ n in l, (∫ x in E, (u n x)^2) ≤ B) :
    (∫ x in E, (f x)^2) ≤ B := by
  let q := rareL2Cutoff hE f
  have hh : Tendsto (fun n ↦ ⟪q,rareL2Cutoff hE (u n)⟫_ℝ) l
      (𝓝 ⟪q,rareL2Cutoff hE f⟫_ℝ) := by
    simp only [rareL2Cutoff_inner]
    exact hWeak (rareL2Cutoff hE q)
  have h : ⟪q,rareL2Cutoff hE f⟫_ℝ ≤ ‖q‖*Real.sqrt B :=
    le_of_tendsto hh (hBound.mono fun n hn ↦ ?_)
  · change ⟪q,q⟫_ℝ ≤ ‖q‖*Real.sqrt B at h
    rw [real_inner_self_eq_norm_sq] at h
    have hq : ‖q‖ ≤ Real.sqrt B := by
      by_cases hq₀ : ‖q‖ = 0
      · rw [hq₀]
        exact Real.sqrt_nonneg _
      · exact le_of_mul_le_mul_left (by nlinarith only [h]) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq₀))
    rw [← rareL2Cutoff_norm_sq hE f,← Real.sq_sqrt hB]
    exact pow_le_pow_left₀ (norm_nonneg _) hq 2
  · have hn' : ‖rareL2Cutoff hE (u n)‖ ≤ Real.sqrt B := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [rareL2Cutoff_norm_sq hE (u n),Real.sq_sqrt hB]
      exact hn
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn' (norm_nonneg _))

theorem exists_rare_weightedL2_of_weak_exponential_tail
    {u : ℕ → EuclideanRealL2} {f : EuclideanRealL2}
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n ↦ ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    {C c β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (hβc : β < c)
    (hTail : ∀ᶠ n in atTop, ∀ R : ℝ, 0 ≤ R →
      (∫ x in (Metric.closedBall 0 R)ᶜ, (u n x)^2) ≤ (C*Real.exp (-c*R))^2) :
    Integrable (fun x : Coordinates 4 ↦ (Real.exp (β*‖x‖)*f x)^2) := by
  apply rareL2_exp_weight_integrable_of_tail f (sq_nonneg C) hβ hβc
  intro R hR
  apply rare_localMass_le_of_weak_convergence hWeak Metric.isClosed_closedBall.measurableSet.compl
    (by positivity)
  filter_upwards [hTail] with n hn
  have h := hn R hR
  rw [mul_pow,← Real.exp_nat_mul] at h
  exact h.trans_eq (congrArg (fun t : ℝ ↦ C^2*Real.exp t)
    (show (↑(2:ℕ):ℝ)*(-c*R) = -(2*c*R) by push_cast; ring))

end FixedMass
