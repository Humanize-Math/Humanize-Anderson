import FixedMass.RareExactKato
import FixedMass.RareMollifiedSobolev
import FixedMass.RareSmoothTruncatedEnergy
import FixedMass.RareFixedTruncationEnergy
import FixedMass.RareTruncatedFormEnergy

/-! The limiting weak equation gives the actual form-domain energy
inequality once the L⁴ upgrade has been obtained. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem rare_fixed_truncations_of_weakEquation
    (u F : EuclideanRealL2) (h B : Coordinates 4 → ℝ)
    (hh : MemLp h 2 volume) {μ : ℝ}
    (hBu : Integrable (fun x => B x*u x))
    (hEq : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B μ u x)) :
    ∀ (K : ℝ) (hK : 0 ≤ K),
      ∃ du₀ : Fin 4 → EuclideanRealL2, hasWeakGradient4 (rareFormTruncateL2 K hK u) (fun i => du₀ i) ∧
        gradientEnergy4 (fun i => du₀ i)+μ*(∫ x,B x*(u x*rareFormTruncate K (u x))) ≤
          (∫ x,F x*rareFormTruncate K (u x))+(∫ x,h x*(u x*rareFormTruncate K (u x))) := by
  let U (n : ℕ) := rareMollifierL2 n u
  let V (n : ℕ) := rareMollify (rareMollifier n) u
  let G := rareFormFirstSource h B μ u
  let F₂ (n : ℕ) := rareMollifierL2 n F
  let F₁ (n : ℕ) := rareMollify (rareMollifier n) G
  have hG : Integrable G := integrable_rareFormFirstSource u h B μ hh hBu
  have hU := tendsto_rareMollifierL2 u
  have hUae : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => U n x) atTop (𝓝 (u x)) := by
    filter_upwards [rareMollify_ae_tendsto (⇑u) ((Lp.memLp u).locallyIntegrable (by norm_num)),
      ae_all_iff.2 (fun n => rareMollifierL2_coe n u)] with x hx hV
    exact hx.congr' (.of_forall fun n => (hV n).symm)
  have hF₂ := tendsto_rareMollifierL2 F
  have hF₁ (n : ℕ) : Integrable (F₁ n) := rareMollify_integrable_of_integrable hG n
  have hF₁l := tendsto_rareMollify_L1 hG
  have hEqn := rareMollified_limit_source_eq u F G hG hEq
  have hTrunc (K : ℝ) (hK : 0 ≤ K) :
      ∃ du₀ : Fin 4 → EuclideanRealL2, hasWeakGradient4 (rareFormTruncateL2 K hK u) (fun i => du₀ i) ∧
        gradientEnergy4 (fun i => du₀ i)+μ*(∫ x,B x*(u x*rareFormTruncate K (u x))) ≤
          (∫ x,F x*rareFormTruncate K (u x))+(∫ x,h x*(u x*rareFormTruncate K (u x))) := by
    have hSmooth (n : ℕ) :
        ∃ dv : Fin 4 → EuclideanRealL2, hasWeakGradient4 (rareFormTruncateL2 K hK (U n)) (fun i => dv i) ∧
          gradientEnergy4 (fun i => dv i) ≤ (∫ x,F₂ n x*rareFormTruncate K (U n x))+
            (∫ x,F₁ n x*rareFormTruncate K (U n x)) := by
      have hVsm : ContDiff ℝ ∞ (V n) := continuousDiff_rareMollify
        (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n)
        ((Lp.memLp u).locallyIntegrable (by norm_num))
      obtain ⟨dv,hD,he⟩ := rare_smooth_truncation_energy hVsm (rareMollify_memLp_two n u)
        (fun i => memLp_rareDirectionalDerivative_rareMollify_two (rareMollifier_contDiff n)
          (rareMollifier_hasCompactSupport n) (Lp.memLp u) (Pi.single i 1))
        (fun i => memLp_rareDirectionalSecond_rareMollify_two (rareMollifier_contDiff n)
          (rareMollifier_hasCompactSupport n) (Lp.memLp u) (Pi.single i 1)) hK
      refine ⟨dv,?_,?_⟩
      · simpa only [V,U,rareMollify_toLp_eq] using hD
      · refine he.trans_eq ?_
        have hI : (∫ x,rareStrongNegLaplacian (V n) x*rareFormTruncate K (V n x)) =
            ∫ x,(F₂ n x+F₁ n x)*rareFormTruncate K (U n x) := by
          apply integral_congr_ae
          filter_upwards [hEqn n,rareMollifierL2_coe n u] with x hx hU'
          change rareStrongNegLaplacian (V n) x*rareFormTruncate K (V n x) =
            (F₂ n x+F₁ n x)*rareFormTruncate K (U n x)
          change rareStrongNegLaplacian (V n) x = F₂ n x+F₁ n x at hx
          change U n x = V n x at hU'
          rw [hx,hU']
        have hInt₂ : Integrable (fun x => F₂ n x*rareFormTruncate K (U n x)) :=
          (Lp.memLp (F₂ n)).integrable_mul (memLp_rareFormTruncate K hK (U n))
        have hInt₁ : Integrable (fun x => F₁ n x*rareFormTruncate K (U n x)) := by
          refine ((hF₁ n).norm.const_mul K).mono' ((hF₁ n).aestronglyMeasurable.mul
            ((continuous_rareFormTruncate K).comp_aestronglyMeasurable (Lp.memLp (U n)).aestronglyMeasurable))
            (.of_forall fun x => ?_)
          rw [norm_mul,Real.norm_eq_abs (rareFormTruncate K (U n x)),
            abs_rareFormTruncate K _ hK,mul_comm K]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
        rw [hI]
        simp_rw [add_mul]
        exact integral_add hInt₂ hInt₁
    choose dv hD hEn using hSmooth
    exact rare_fixed_truncation_energy_of_smooth_limits U u hU hUae F₂ F hF₂ F₁ hF₁ h B hh hBu hF₁l K hK dv hD hEn
  exact hTrunc

theorem rare_form_energy_of_L4_weakEquation
    (u F : EuclideanRealL2) (h B : Coordinates 4 → ℝ)
    (hh : MemLp h 2 volume) (hu₄ : MemLp (⇑u) 4 volume)
    {μ : ℝ} (hμ : 0 < μ) (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x))
    (hEq : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B μ u x)) :
    ∃ du : Fin 4 → EuclideanRealL2, hasWeakGradient4 u (fun i => du i) ∧
      Integrable (fun x => B x*(u x)^2) ∧
      gradientEnergy4 (fun i => du i)+μ*(∫ x,B x*(u x)^2) ≤
        (∫ x,F x*u x)+(∫ x,h x*(u x)^2) := by
  have hTrunc := rare_fixed_truncations_of_weakEquation u F h B hh hBu hEq
  choose du hWeak hEnergy using fun n : ℕ => hTrunc (n : ℝ) (Nat.cast_nonneg n)
  exact rare_form_energy_of_truncated_inequalities u F h B hh hu₄ hB hBu hμ du hWeak hEnergy

end FixedMass
