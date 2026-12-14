import FixedMass.PhysicalCovarianceDerivativeUniform
import FixedMass.PhysicalArityClockFixedHeat

/-! The covariance forcing in the third-defect estimate uses the
same mass bands as the projected clock, for any observation heat. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalCovarianceClockForcingUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalCovarianceClock_forcing_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε B δ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
      (hδ : 0 < δ) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) {u v : ℝ},
      let μ := physicalScreeningProductLaw P L Q
      let init := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm init Q
      let raw := physicalScreeningOnProduct m hm init Q
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let V := ordinaryEffectivePath hm r₀ U.operator
      let Vraw := ordinaryEffectivePath hm r₀ raw.operator
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      (r v)^2 ≤ 1/2 → (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (hr u) (3*δ) (U.operator ω)) →
      ∀ s ∈ Icc u v, ∀ A M Q₃ : ℝ, 0 ≤ A → 0 ≤ M → 0 ≤ Q₃ →
        (r s)^2*‖physicalArityFullMass μ (ht₀ s) (V s) 1‖ ≤ A →
        ‖physicalArityFullMass μ (ht₀ s) (V s) 2‖ ≤ M →
        physicalArityProfile μ (ht₀ s) (V s) (r s) 8 3 ≤ ENNReal.ofReal Q₃ →
        ∀ {θ : ℝ} (hθ : 0 < θ),
          let b (w : ℝ) := physicalArityFullMass μ hθ (Vraw w) 2
          ‖physicalArityFullMass μ hθ (V s) 2‖ ≤ M ∧ ‖b s‖ ≤ M ∧
          ‖deriv b s‖ ≤ C*(Q₃+A*M+(1+m)*M^2) ∧
          ‖∫ x : Fin 2 × Bool → UnitTorus,physicalFrozenCumulantGenerator μ hm hr₀ hθ U.operator x s‖ ≤
            C*(Q₃+A*M+(1+m)*M^2) := by
  obtain ⟨C,hC,hFlow⟩ := exists_physicalCovarianceDerivative_uniform_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ hm hr₀ hε hB hδ strength counterterm L n Q u v
    μ init U raw r hr V Vraw ht₀ hHalf hRatio hPost s hs A M Q₃ hA hM hQ₃ hAband hBband hQ θ hθ b
  have hMass := physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ hθ init L Q hRatio hPost s hs
  have hA' : ‖((r s)^2 : ℝ)*physicalArityFullMass μ hθ (Vraw s) 1‖ ≤ A := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← hMass.1]
    exact hAband
  have hB' : ‖b s‖ ≤ M := by
    dsimp only [b]
    rw [← hMass.2]
    exact hBband
  have hValid : physicalArityFullMass μ hθ (V s) 2 = b s :=
    physicalArityFullMass_validEffectivePath P L Q hm hθ init s 2
  have hh := @hFlow Ω _ P _ φ W m r₀ ε B δ θ hm hr₀ hε hB hδ hθ strength counterterm L n Q u v
    hHalf hRatio hPost s hs A M Q₃ hA hM hQ₃ hA' hB' hQ
  exact ⟨hValid.symm ▸ hB',hB',hh.1,hh.2⟩

end FixedMass
