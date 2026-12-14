import FixedMass.PhysicalArityProfileValidLowComponents
import FixedMass.PhysicalScreenedClockGap
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The two diagonal/projected comparisons at each true prefix of the
physical clock. The bounds also hold at the pre-jump end of a piece. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfileClockLowComponentsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalArityProfile_clock_lowComponents {α : ℝ} (hα : 0 < α) :
    ∃ C₁ C₂ J₁ J₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {m r₀ δ ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
        (strength counterterm L : ℝ) (n : ℕ) (Q : (j : ℕ) → Fin j → ScreeningRadius)
        (t : ℕ → ℝ) (S : ℝ),
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U (j : ℕ) := physicalScreeningValidOnProduct hm U₀ (Q j)
      let r (s : ℝ) := Real.exp s*r₀
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U j).operator
      let hT (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let Y (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (hT s) (fun _ : Fin 1 ↦ V j s) physicalMeanEndpointOrder))
      let Z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (hT s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (hT s) (V j s) (r s) 8
      let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (hT s) (V j s) 1‖
      let b (j : ℕ) (s : ℝ) := physicalArityFullMass (μ j) (hT s) (V j s) 2
      let c (j : ℕ) := if j=n then S else t (j+1)
      (∀ j ≤ n, (r (c j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos (t j)) hr₀) (3*δ) ((U j).operator ω)) →
      ∀ j ≤ n, ∀ s ∈ Icc (t j) (c j),
        q j s 1 ≤ ENNReal.ofReal (C₁*a j s+Y j s) ∧ q j s 2 ≤ ENNReal.ofReal (C₂*‖b j s‖+Z j s) ∧
        ENNReal.ofReal (Y j s) ≤ ENNReal.ofReal J₁*q j s 1 ∧ ENNReal.ofReal (Z j s) ≤ ENNReal.ofReal J₂*q j s 2 := by
  obtain ⟨C₁,C₂,J₁,J₂,hC₁,hC₂,hJ₁,hJ₂,hLow⟩ := exists_physicalArityProfile_valid_lowComponents hα
  refine ⟨C₁,C₂,J₁,J₂,hC₁,hC₂,hJ₁,hJ₂,?_⟩
  intro Ω _ P _ φ W m r₀ δ ε B hm hr₀ hδ hε hB strength counterterm L n Q t S
    μ U₀ U r V hT Y Z q a b c hRatio hPost j hj s hs
  have hr (u : ℝ) : 0 < r u := mul_pos (Real.exp_pos _) hr₀
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hSmall : (r s)^2 ≤ (1+δ/2)*(r (t j))^2 :=
    (pow_le_pow_left₀ (hr s).le (hMon hs.2) 2).trans (hRatio j hj)
  have hGap (ω : Ω × (Fin j → UnitTorusCandidate)) : physicalScreeningGapAt m hm (hr s) δ ((U j).operator ω) :=
    physicalScreeningGapAt_between hm (hr (t j)) (hr s) hδ (hMon hs.1) hSmall _ (hPost j hj ω)
  have hEq : V j s = effectivePotential (cutoffGreen m ((r s)^2) hm (pow_pos (hr s) 2)) ∘ (U j).operator :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ (hr s) (U j).operator s rfl
  have hClock : cutoffTime r₀ s = (r s)^2 := cutoffTime_eq_clockRadius_sq r₀ s
  let V₀ := effectivePotential (cutoffGreen m ((r s)^2) hm (pow_pos (hr s) 2)) ∘ (U j).operator
  let hₛ := mul_pos hα (sq_pos_of_pos (hr s))
  have hHeat {I : Type} [Fintype I] (A : I → Ω × (Fin j → UnitTorusCandidate) → UnitTorusOperator) :
      physicalHeatCumulant (μ j) (hT s) A =
        physicalHeatCumulant (μ j) hₛ A :=
    physicalHeatCumulant_eq_of_time_eq _ _ _ (congrArg (α*·) hClock) A
  have hF (k : ℕ) : physicalHeatCumulant (μ j) (hT s) (fun _ : Fin k ↦ V j s) =
      physicalHeatCumulant (μ j) hₛ (fun _ : Fin k ↦ V₀) := by
    rw [hEq]
    exact hHeat _
  have hMass (k : ℕ) : physicalArityFullMass (μ j) (hT s) (V j s) k =
      physicalArityFullMass (μ j) hₛ V₀ k := by unfold physicalArityFullMass; rw [hF]
  have hQ (k : ℕ) : q j s k = physicalArityProfile (μ j) hₛ V₀ (r s) 8 k := by
    unfold q physicalArityProfile
    rw [hF]
  have hA : a j s = (r s)^2*‖physicalArityFullMass (μ j) hₛ V₀ 1‖ := by unfold a; rw [hMass]
  have hB' : b j s = physicalArityFullMass (μ j) hₛ V₀ 2 := hMass 2
  have hY : Y j s = ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*(r s)^2)
      (physicalRelativeCumulant (μ j) hₛ (fun _ : Fin 1 ↦ V₀) physicalMeanEndpointOrder)) := by
    unfold Y physicalRelativeCumulant
    rw [hF,hClock]
  have hZ : Z j s = ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
      (physicalRelativeCumulant (μ j) hₛ (fun _ : Fin 2 ↦ V₀) coarseCovarianceOrder)) := by
    unfold Z physicalRelativeCumulant
    rw [hF,hClock]
  have h := @hLow Ω _ P _ φ W m (r s) δ ε B hm (hr s) hδ hε hB strength counterterm L j (Q j) hGap
  rw [hQ 1,hQ 2,hA,hB',hY,hZ]
  exact h

end FixedMass
