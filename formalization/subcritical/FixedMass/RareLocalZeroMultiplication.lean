import FixedMass.RareWeakLimitTesting
import FixedMass.RareEuclideanHeat

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem tendsto_rare_local_zero_multiplication_of_tight
    (u v : ℕ → EuclideanRealL2) (a : ℕ → Coordinates 4 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (closedBall 0 M)ᶜ, (u n x)^2) < ε^2)
    (hA : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a n x‖ ≤ C)
    (hZ : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ closedBall 0 M → a n x = 0)
    (hV : ∀ᶠ n in atTop, ⇑(v n) =ᵐ[volume] (fun x ↦ a n x*u n x)) :
    Tendsto v atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(C+1)
  have hd : 0 < d := div_pos hε (by positivity)
  obtain ⟨M,hM⟩ := hTight d hd
  let E := closedBall (0:Coordinates 4) M
  have hE : MeasurableSet E := isClosed_closedBall.measurableSet
  filter_upwards [hM,hZ M,hA,hV] with n hn hZn hAn hv
  rw [dist_zero_right]
  have hBound : ‖v n‖^2 ≤ C^2*∫ x in Eᶜ,(u n x)^2 := by
    rw [← rareL2_integral_sq,← integral_const_mul,← integral_indicator hE.compl]
    apply integral_mono_ae (rareEuclideanL2_integrable_sq _) ((rareEuclideanL2_integrable_sq _).const_mul _ |>.indicator hE.compl)
    filter_upwards [hZn,hAn,hv] with x hx hxA hxV
    by_cases h : x ∈ E
    · rw [indicator_of_not_mem (show x ∉ Eᶜ from not_not.mpr h),hxV,hx h,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
    · rw [indicator_of_mem (show x ∈ Eᶜ from h),hxV,mul_pow,← sq_abs (a n x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxA _) (sq_nonneg _)
  have hV' : ‖v n‖ ≤ C*d := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hd.le)).mp
    rw [mul_pow]
    exact hBound.trans (mul_le_mul_of_nonneg_left hn.le (sq_nonneg _))
  have hd' : C*d < ε := by
    dsimp only [d]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hε])
  exact hV'.trans_lt hd'

theorem tendsto_rare_tested_local_zero_of_tight
    (u : ℕ → EuclideanRealL2) (v w : ℕ × ℕ → EuclideanRealL2)
    (a : ℕ × ℕ → Coordinates 4 → ℝ)
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (closedBall 0 M)ᶜ, (u n x)^2) < ε^2)
    (hA : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖a (j,n) x‖ ≤ C)
    (hZ : ∀ j M, ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ closedBall 0 M → a (j,n) x = 0)
    (hV : ∀ j, ∀ᶠ n in atTop, ⇑(v (j,n)) =ᵐ[volume] (fun x ↦ a (j,n) x*u n x))
    (hW : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖w (j,n)‖ ≤ C) :
    Tendsto (fun p ↦ ⟪w p,v p⟫_ℝ) rareIteratedLimit (𝓝 0) := by
  apply tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ ↦ 0) _ tendsto_const_nhds
  intro j
  obtain ⟨C,hC,hA'⟩ := hA j
  obtain ⟨D,hD,hW'⟩ := hW j
  have hv := tendsto_rare_local_zero_multiplication_of_tight u (fun n ↦ v (j,n)) (fun n ↦ a (j,n))
    hC hTight hA' (hZ j) (hV j)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := hv.norm.const_mul D
  rw [norm_zero,mul_zero] at h
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (hW'.mono fun n hn ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) h

end FixedMass
