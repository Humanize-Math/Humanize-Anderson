import FixedMass.PhysicalThirdDefectPrefixEnvelope
import FixedMass.PhysicalThirdDefectSourceEnvelope

/-! The third-order defect bounds in the ordinary bootstrap, applied
to the actual screened cumulants and frozen variance derivative. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalThirdDefectPrefixQuantitativeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_physicalThirdDefectPrefix_quantitative {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C J L₀ : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (a : ℕ → ℝ) (ha : Monotone a)
      {T : ℝ}, a n ≤ T → a 0 = 0 → ∀ {Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ M₀ D : ℝ},
      0 ≤ Q₁ → 0 ≤ Q₂ → 0 ≤ Q₃ → 0 ≤ Q₄ → 0 ≤ Z₀ → 0 ≤ Z₁ → 0 ≤ M₀ → 0 ≤ D →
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
      let Z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s)
        (removeCumulantDiagonal (α*cutoffTime r₀ s)
          (physicalRelativeCumulant (μ j) (h s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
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
      (∀ j ≤ n, ∀ s ∈ Ioo (a j) (β j), q j s 1 ≤ ENNReal.ofReal Q₁ ∧
        q j s 2 ≤ ENNReal.ofReal (Q₂+Z j s) ∧ q j s 3 ≤ ENNReal.ofReal Q₃ ∧ q j s 4 ≤ ENNReal.ofReal Q₄ ∧
        Z j s ≤ Z₀+Z₁*Real.exp (-2*s) ∧ ‖b j s‖ ≤ M₀ ∧ ‖db j s‖ ≤ D) →
      let B₂ := 2*Q₂+3*(Z₀+Z₁)
      let E₀ := Q₄+Q₁*Q₃+Z₀*B₂+(m*(r T)^2)*M₀^2+2*M₀*D
      let E₁ := Z₁*B₂
      ordinaryCumulantNorm 3 (r T) (F n T) ≤ ordinaryCumulantNorm 3 (r T) (F 0 (a 0)) +
        C*(E₀/2+E₁*Real.exp (-T))+(n : ℝ)*J*L⁻¹^N := by
  obtain ⟨C,J,L₀,hC,hJ,hL₀,hFlow⟩ := exists_physicalThirdDefectPrefixFlow_envelope (P := P)
    hm hδ hα hα' hA hB hc hM N
  refine ⟨C,J,L₀,hC,hJ,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q a ha T hnT h₀
    Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ M₀ D hQ₁ hQ₂ hQ₃ hQ₄ hZ₀ hZ₁ hM₀ hD
    r hr hT h U μ U' Uv V S F b db q Z β hRT hPrefix hRadius hRatio hPost hGeom hRare hMass hBudget
    B₂ E₀ E₁
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hE₁ : 0 ≤ E₁ := mul_nonneg hZ₁ hB₂
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hβ (j : ℕ) (hj : j ≤ n) : β j ≤ T := by
    by_cases h : j=n
    · simp only [β,if_pos h,le_refl]
    · simpa only [β,if_neg h] using (ha (lt_of_le_of_ne hj h)).trans hnT
  have hIn (j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : s ∈ Ioo (a j) (β j)) :
      q j s 4+q j s 1*q j s 3+ENNReal.ofReal (Z j s)*(2*q j s 2+ENNReal.ofReal (Z j s))+
        ENNReal.ofReal (m*cutoffTime r₀ s*‖b j s‖^2+2*‖b j s‖*‖db j s‖) ≤
          ENNReal.ofReal (E₀+E₁*Real.exp (-2*s)) := by
    obtain ⟨h1,h2,h3,h4,hZ,hB',hDb⟩ := hBudget j hj s hs
    have hs₀ : 0 ≤ s := h₀ ▸ (ha (Nat.zero_le j)).trans hs.1.le
    have hZ' : 0 ≤ Z j s := scaledCumulantNorm_nonneg (hr s) (4-2*(2:ℤ)) _
    have hTime : cutoffTime r₀ s ≤ (r T)^2 := by
      rw [cutoffTime_eq_clockRadius_sq]
      exact pow_le_pow_left₀ (hr s).le (hMon (hs.2.le.trans (hβ j hj))) _
    exact physicalThirdDefectSourceEnvelope_le (q := q j s) hs₀ hQ₁ hQ₂ hQ₃ hQ₄ h1 h2 h3 h4
      ⟨hZ',hZ⟩ hZ₀ hZ₁ ⟨norm_nonneg _,hB'⟩ ⟨norm_nonneg _,hDb⟩
      ⟨mul_nonneg hm.le (cutoffTime_pos hr₀ s).le,mul_le_mul_of_nonneg_left hTime hm.le⟩
  exact @hFlow φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q a ha T hnT h₀
    E₀ E₁ hE₀ hE₁ hRT hPrefix hRadius hRatio hPost hGeom hRare hMass hIn

end FixedMass
