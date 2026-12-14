import FixedMass.PhysicalThirdDefectPrefixFlow
import FixedMass.ThirdDefectClockEnvelope

/-! Quantitative integration of a constant and a microscopic
exponential forcing on the actual third-defect prefix. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalThirdDefectPrefixEnvelopeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4300000 in
theorem exists_physicalThirdDefectPrefixFlow_envelope {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C J L₀ : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (a : ℕ → ℝ) (ha : Monotone a)
      {T : ℝ}, a n ≤ T → a 0 = 0 → ∀ {D₀ D₁ : ℝ}, 0 ≤ D₀ → 0 ≤ D₁ →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let hT := mul_pos hα (cutoffTime_pos hr₀ T)
      let h (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningOnProduct m hm U (Q j)
      let Uv (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (Uv j).operator
      let S (j : ℕ) := Q (j+1) (Fin.last j)
      let F (j : ℕ) := physicalThirdDefectAtHeat (μ j) (r₀ := r₀) hm hT (U' j).operator
      let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) hT (V j s) 2
      let db (j : ℕ) (s : ℝ) := ∫ x : Fin 2 × Bool → UnitTorus,
        physicalFrozenCumulantGenerator (μ j) hm hr₀ hT (Uv j).operator x s
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (h s) (V j s) (r s) 8
      let Z (j : ℕ) (s : ℝ) := ENNReal.ofReal (ordinaryCumulantNorm 2 (r s)
        (removeCumulantDiagonal (α*cutoffTime r₀ s)
          (physicalRelativeCumulant (μ j) (h s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder)))
      let β (j : ℕ) := if j = n then T else a (j+1)
      r T ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (S j).radius = r (a (j+1))) →
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (a j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (a j)) (3*δ) ((Uv j).operator ω)) →
      (∀ j < n, 2*Real.pi*(S j).radius ≤ 1 ∧ 4*(α*(S j).radius^2) ≤ 1 ∧
        (S j).width = B*(S j).radius ∧ (S j).width ≤ 8 ∧ 0 < (S j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ A*(S j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (S j) (U' j) p 0 < 5*(S j).delta} ≤
        ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j < n, ‖b j (a (j+1))‖+‖b (j+1) (a (j+1))‖ ≤ M) →
      (∀ j ≤ n, ∀ s ∈ Ioo (a j) (β j), q j s 4+q j s 1*q j s 3+Z j s*(2*q j s 2+Z j s)+
        ENNReal.ofReal (m*cutoffTime r₀ s*‖b j s‖^2+2*‖b j s‖*‖db j s‖) ≤ ENNReal.ofReal (D₀+D₁*Real.exp (-2*s))) →
      ordinaryCumulantNorm 3 (r T) (F n T) ≤ ordinaryCumulantNorm 3 (r T) (F 0 (a 0)) +
        C*(D₀/2+D₁*Real.exp (-T))+(n : ℝ)*J*L⁻¹^N := by
  obtain ⟨C,J,L₀,hC,hJ,hL₀,hFlow⟩ := exists_physicalThirdDefectPrefixFlow_le (P := P)
    hm hδ hα hα' hA hB hc hM N
  refine ⟨C,J,L₀,hC,hJ,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q a ha T hnT h₀
    D₀ D₁ hD₀ hD₁ r hr hT h U μ U' Uv V S F b db q Z β hRT hPrefix hRadius hRatio hPost hGeom hRare hMass hD
  let D (s : ℝ) := D₀+D₁*Real.exp (-2*s)
  have hD' : ∀ s, 0 ≤ D s := fun s ↦ add_nonneg hD₀ (mul_nonneg hD₁ (Real.exp_nonneg _))
  have hDC : Continuous D := continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hWC : Continuous (fun s : ℝ ↦ Real.exp (-2*(T-s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hI := (hWC.mul hDC).intervalIntegrable (μ := volume) (a 0) T
  have hT₀ : 0 ≤ T := h₀ ▸ (ha (Nat.zero_le n)).trans hnT
  have hh : ordinaryCumulantNorm 3 (r T) (F n T) ≤ ordinaryCumulantNorm 3 (r T) (F 0 (a 0))+
      C*(∫ s in (a 0)..T,Real.exp (-2*(T-s))*D s)+(n : ℝ)*J*L⁻¹^N :=
    @hFlow φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q a ha T hnT D hRT hPrefix hRadius
      hRatio hPost hGeom hRare hMass hI (fun j hj s hs ↦ ⟨hD' s,hD j hj s hs⟩)
  have hTime : (∫ s in (a 0)..T,Real.exp (-2*(T-s))*D s) ≤ D₀/2+D₁*Real.exp (-T) := by
    rw [h₀]
    exact thirdDefect_clockConvolution_le hT₀ hD₀ hD₁
  exact hh.trans (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hTime hC) _) _)

end FixedMass
