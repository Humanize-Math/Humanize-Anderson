import FixedMass.PhysicalOrdinaryValidJumpAtOutput
import FixedMass.PhysicalValidCovarianceMass
import FixedMass.PhysicalThirdTreeAtRadii
import FixedMass.ThirdDefectJump

/-! Variation of the true connected third defect during one physical
screening step, including the jump of its squared covariance mass. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalThirdDefectValidJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2700000 in
theorem exists_physicalThirdDefectValidJump_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε L R : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hR : 0 < R),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let t := mul_pos hα (sq_pos_of_pos hR)
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L q₀
      let μ₁ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ R → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₀.operator (validScreeningSample p))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₁.operator (validScreeningSample p))) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let V₀ (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential K (U₀.operator p)
      let V₁ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := effectivePotential K (U₁.operator p)
      let b₀ := physicalArityFullMass μ₀ t V₀ 2
      let b₁ := physicalArityFullMass μ₁ t V₁ 2
      let F₀ := physicalRelativeCumulant μ₀ t (fun _ : Fin 3 ↦ V₀) taggedThirdCompleteEndpointOrder4.symm
      let F₁ := physicalRelativeCumulant μ₁ t (fun _ : Fin 3 ↦ V₁) taggedThirdCompleteEndpointOrder4.symm
      let T := physicalThirdTreeAtHeat (α*R^2) (r^2)
      ‖b₀‖+‖b₁‖ ≤ M →
      Integrable (fun z ↦ F₀ z-b₀^2*T z) ∧ Integrable (fun z ↦ F₁ z-b₁^2*T z) ∧
      ordinaryCumulantNorm 3 R (fun z ↦ (F₁ z-b₁^2*T z)-(F₀ z-b₀^2*T z)) ≤ C*L⁻¹^N ∧
      ‖b₁-b₀‖ ≤ C*L⁻¹^N := by
  obtain ⟨C₂,L₂,hC₂,hL₂,hJump₂⟩ := exists_physicalOrdinaryValidJumpAtOutput_le (P := P)
    hm hδ hα hA hB hc (k := 2) le_rfl coarseCovarianceOrder N
  obtain ⟨C₃,L₃,hC₃,hL₃,hJump₃⟩ := exists_physicalOrdinaryValidJumpAtOutput_le (P := P)
    hm hδ hα hA hB hc (k := 3) (by decide) taggedThirdCompleteEndpointOrder4.symm N
  obtain ⟨D,hD,hTree⟩ := exists_physicalThirdTree_atRadii_norm_le hα
  let C := C₃+C₂+M*C₂*D
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₀ : C₃+M*C₂*D ≤ C := by
    dsimp only [C]
    linarith
  have hC₁ : C₂ ≤ C := by
    dsimp only [C]
    linarith only [hC₃,mul_nonneg (mul_nonneg hM hC₂) hD]
  refine ⟨C,max L₂ L₃,hC,hL₂.trans (le_max_left _ _),?_⟩
  intro n φ W Bclamp ε L R hBclamp hε hR hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁
    hrR hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁ K V₀ V₁ b₀ b₁ F₀ F₁ T hMass
  have hL₂' := (le_max_left L₂ L₃).trans hL
  have hL₃' := (le_max_right L₂ L₃).trans hL
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₂.trans hL₂'))) _
  have h₂ := hJump₂ φ W hBclamp hε hR hL₂' strength counterterm q hrR hr₁ hπ hTime hWidth hSmall
    hΔ hReach hRare hGap₀ hGap₁
  have h₃ := hJump₃ φ W hBclamp hε hR hL₃' strength counterterm q hrR hr₁ hπ hTime hWidth hSmall
    hΔ hReach hRare hGap₀ hGap₁
  let Z₀ := physicalRelativeCumulant μ₀ t (fun _ : Fin 2 ↦ V₀) coarseCovarianceOrder
  let Z₁ := physicalRelativeCumulant μ₁ t (fun _ : Fin 2 ↦ V₁) coarseCovarianceOrder
  have hZ₀ : Integrable Z₀ := h₂.1
  have hZ₁ : Integrable Z₁ := h₂.2.1
  have hB₀ : (∫ z,Z₀ z) = b₀ :=
    integral_physicalRelativeCovariance_eq_arityFullMass_of_validGap φ W hm hr t hδ
      hBclamp hε strength counterterm L q₀ hGap₀
  have hB₁ : (∫ z,Z₁ z) = b₁ :=
    integral_physicalRelativeCovariance_eq_arityFullMass_of_validGap φ W hm hr t hδ
      hBclamp hε strength counterterm L q hGap₁
  have hbd := ordinaryCumulantNorm_two_integral_le hR (hZ₁.sub hZ₀)
  change ‖∫ z,Z₁ z-Z₀ z‖ ≤ ordinaryCumulantNorm 2 R (fun z ↦ Z₁ z-Z₀ z) at hbd
  rw [integral_sub hZ₁ hZ₀,hB₀,hB₁] at hbd
  have hb : ‖b₁-b₀‖ ≤ C₂*L⁻¹^N := hbd.trans h₂.2.2.1
  have hT : Integrable T := integrable_physicalThirdTree_atRadii hα hr hR
  have hF₀ : Integrable F₀ := h₃.1
  have hF₁ : Integrable F₁ := h₃.2.1
  refine ⟨hF₀.sub (hT.const_mul _),hF₁.sub (hT.const_mul _),?_,hb.trans (mul_le_mul_of_nonneg_right hC₁ hLpow)⟩
  have hT₀ : 0 ≤ ordinaryCumulantNorm 3 R T := scaledCumulantNorm_nonneg hR (4-2*(3:ℤ)) T
  have hTc : ordinaryCumulantNorm 3 R T ≤ D := hTree hr hrR
  have hh := ordinaryThirdDefect_jump_norm_le hR (hF₁.sub hF₀) hT b₀ b₁
  refine hh.trans ((add_le_add h₃.2.2.1 (mul_le_mul
    (mul_le_mul hMass hb (norm_nonneg _) hM) hTc hT₀
    (mul_nonneg hM (mul_nonneg hC₂ hLpow)))).trans ?_)
  exact (show _ = (C₃+M*C₂*D)*L⁻¹^N by ring).le.trans (mul_le_mul_of_nonneg_right hC₀ hLpow)

end FixedMass
