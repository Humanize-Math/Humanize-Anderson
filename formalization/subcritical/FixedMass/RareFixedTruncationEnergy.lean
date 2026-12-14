import FixedMass.RareFormTruncation
import FixedMass.RareFormTestConvergence

/-! Passing the energy at one fixed truncation through the smooth
approximation of the rare weak equation. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

private theorem rare_integral_mul_eq_inner_truncate (F u : EuclideanRealL2) (K : ℝ) (hK : 0 ≤ K) :
    (∫ x,F x*rareFormTruncate K (u x)) = ⟪F,rareFormTruncateL2 K hK u⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rareFormTruncateL2_coe K hK u] with x hx
  change F x*rareFormTruncate K (u x) = ⟪F x,rareFormTruncateL2 K hK u x⟫_ℝ
  rw [hx]
  simp [RCLike.inner_apply',mul_comm]

theorem rare_fixed_truncation_energy_of_smooth_limits
    (u : ℕ → EuclideanRealL2) (u₀ : EuclideanRealL2) (hU : Tendsto u atTop (𝓝 u₀))
    (hUae : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => u n x) atTop (𝓝 (u₀ x)))
    (F₂ : ℕ → EuclideanRealL2) (F : EuclideanRealL2) (hF₂ : Tendsto F₂ atTop (𝓝 F))
    (F₁ : ℕ → Coordinates 4 → ℝ) (hF₁ : ∀ n, Integrable (F₁ n))
    (h B : Coordinates 4 → ℝ) (hh : MemLp h 2 volume) {μ : ℝ}
    (hBu : Integrable (fun x => B x*u₀ x))
    (hF₁l : Tendsto (fun n => ∫ x,‖F₁ n x-(h x*u₀ x-μ*B x*u₀ x)‖) atTop (𝓝 0))
    (K : ℝ) (hK : 0 ≤ K) (du : ℕ → Fin 4 → EuclideanRealL2)
    (hGrad : ∀ n, hasWeakGradient4 (rareFormTruncateL2 K hK (u n)) (fun i => du n i))
    (hE : ∀ n, gradientEnergy4 (fun i => du n i) ≤
      (∫ x,F₂ n x*rareFormTruncate K (u n x))+(∫ x,F₁ n x*rareFormTruncate K (u n x))) :
    ∃ du₀ : Fin 4 → EuclideanRealL2, hasWeakGradient4 (rareFormTruncateL2 K hK u₀) (fun i => du₀ i) ∧
      gradientEnergy4 (fun i => du₀ i)+μ*(∫ x,B x*(u₀ x*rareFormTruncate K (u₀ x))) ≤
        (∫ x,F x*rareFormTruncate K (u₀ x))+(∫ x,h x*(u₀ x*rareFormTruncate K (u₀ x))) := by
  let g := rareFormTruncate K
  let G (x : Coordinates 4) := h x*u₀ x-μ*B x*u₀ x
  have hGu : Integrable (fun x => h x*u₀ x) := hh.integrable_mul (Lp.memLp u₀)
  have hG : Integrable G := by simpa only [G,mul_assoc] using hGu.sub (hBu.const_mul μ)
  have hg := continuous_rareFormTruncate K
  have hgBound (t : ℝ) : ‖g t‖ ≤ K := by
    change ‖rareFormTruncate K t‖ ≤ _
    rw [Real.norm_eq_abs,abs_rareFormTruncate K t hK]
    exact min_le_right _ _
  have hTrunc : Tendsto (fun n => rareFormTruncateL2 K hK (u n)) atTop (𝓝 (rareFormTruncateL2 K hK u₀)) :=
    (continuous_rareFormTruncateL2 K hK).continuousAt.tendsto.comp hU
  have hL₂ : Tendsto (fun n => ∫ x,F₂ n x*g (u n x)) atTop (𝓝 (∫ x,F x*g (u₀ x))) := by
    simp_rw [g,rare_integral_mul_eq_inner_truncate _ _ _ hK]
    exact hF₂.inner hTrunc
  have hL₁ := tendsto_integral_L1_mul_bounded_test_of_ae F₁ G hF₁ hG hF₁l
    (fun n x => u n x) u₀ (fun n => (Lp.memLp (u n)).aestronglyMeasurable) hUae hg hK hgBound
  have hEnergy : ∀ᶠ n in atTop, ∑ i, ‖du n i‖ ^ (2 : ℕ) ≤
      (∫ x,F₂ n x*g (u n x))+(∫ x,F₁ n x*g (u n x)) := by
    refine .of_forall fun n => ?_
    simpa only [gradientEnergy4,rareL2_integral_sq,g] using hE n
  obtain ⟨du₀,hWeak,hFinal⟩ :=
    hasWeakGradient4_of_L2_limit_energy_bound _ _ hTrunc du hGrad _ _ (hL₂.add hL₁) hEnergy
  have hTest {A : Coordinates 4 → ℝ} (hA : Integrable A) :
      Integrable (fun x => A x*g (u₀ x)) := by
    refine (hA.norm.const_mul K).mono' (hA.aestronglyMeasurable.mul
      (hg.comp_aestronglyMeasurable (Lp.memLp u₀).aestronglyMeasurable)) (.of_forall fun x => ?_)
    rw [norm_mul,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hgBound _) (norm_nonneg _)
  have hSplit : (∫ x,G x*g (u₀ x)) = (∫ x,h x*(u₀ x*g (u₀ x)))-μ*(∫ x,B x*(u₀ x*g (u₀ x))) := by
    have hL : Integrable (fun x => h x*(u₀ x*g (u₀ x))) := by
      have h := hTest hGu
      simpa only [mul_assoc] using h
    have hR : Integrable (fun x => B x*(u₀ x*g (u₀ x))) := by
      have h := hTest hBu
      simpa only [mul_assoc] using h
    rw [← integral_const_mul,← integral_sub hL (hR.const_mul μ)]
    exact integral_congr_ae (.of_forall fun x => by dsimp [G]; ring)
  rw [hSplit] at hFinal
  exact ⟨du₀,hWeak,by linarith only [hFinal]⟩

end FixedMass
