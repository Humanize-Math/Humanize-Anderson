import FixedMass.PhysicalOrdinaryValidJumpAtOutput
import FixedMass.PhysicalValidCovarianceMass
import FixedMass.ThirdDefectJump

/-! The diagonal mass jumps of the true ordinary cumulants at the
insertion radius. In particular this covers the rescaled mean. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalOrdinaryMassValidJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem exists_physicalOrdinaryMassValidJump_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c)
    {k : ℕ} (hk : 0 < k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Bclamp ε L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let t := mul_pos hα (sq_pos_of_pos hr)
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L q₀
      let μ₁ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₀.operator (validScreeningSample p))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₁.operator (validScreeningSample p))) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let V₀ := effectivePotential K ∘ U₀.operator
      let V₁ := effectivePotential K ∘ U₁.operator
      r^(4-2*(k : ℤ))*‖physicalArityFullMass μ₁ t V₁ k-physicalArityFullMass μ₀ t V₀ k‖ ≤ C*L⁻¹^N := by
  obtain ⟨C,L₀,hC,hL₀,hJump⟩ := exists_physicalOrdinaryValidJumpAtRadius_le (P := P)
    hm hδ hα hA hB hc hk e N
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε L hBclamp hε hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁
    hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁ K V₀ V₁
  let F₀ := physicalRelativeCumulant μ₀ t (fun _ : Fin k ↦ V₀) e
  let F₁ := physicalRelativeCumulant μ₁ t (fun _ : Fin k ↦ V₁) e
  have hJ : Integrable F₀ ∧ Integrable F₁ ∧ ordinaryCumulantNorm k r (fun z ↦ F₁ z-F₀ z) ≤ C*L⁻¹^N :=
    hJump φ W hBclamp hε hL strength counterterm q hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁
  have hM₀ : (∫ z,F₀ z) = physicalArityFullMass μ₀ t V₀ k :=
    integral_physicalRelativeCumulant_eq_arityFullMass_of_validGap φ W hm hr t hδ
      hBclamp hε strength counterterm L q₀ e hGap₀
  have hM₁ : (∫ z,F₁ z) = physicalArityFullMass μ₁ t V₁ k :=
    integral_physicalRelativeCumulant_eq_arityFullMass_of_validGap φ W hm hr t hδ
      hBclamp hε strength counterterm L q e hGap₁
  have h := scaledCumulantNorm_integral_le hr (4-2*(k:ℤ)) (hJ.2.1.sub hJ.1)
  change r^(4-2*(k : ℤ))*‖∫ z,F₁ z-F₀ z‖ ≤ ordinaryCumulantNorm k r (fun z ↦ F₁ z-F₀ z) at h
  rw [integral_sub hJ.2.1 hJ.1,hM₁,hM₀] at h
  exact h.trans hJ.2.2

end FixedMass
