import FixedMass.PhysicalOrdinaryMassRiccatiDrifts

/-! The true two zero modes and their scalar residuals on a valid
physical clock interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalOrdinaryMassRiccatiIntervalUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
theorem exists_physicalOrdinaryMassRiccatiInterval_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C K H Kb : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ H ∧ 0 ≤ Kb ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {m r₀ ε B δ t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
        (hδ : 0 < δ) (ht : 0 < t) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
        {u v : ℝ},
      let μ := physicalScreeningProductLaw P L Q
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ Q
      let raw := physicalScreeningOnProduct m hm U₀ Q
      let r (s : ℝ) := Real.exp s*r₀
      let V := ordinaryEffectivePath hm r₀ U.operator
      let rawV := ordinaryEffectivePath hm r₀ raw.operator
      let a (s : ℝ) := ((r s)^2 : ℝ)*physicalArityFullMass μ ht (rawV s) 1
      let b (s : ℝ) := physicalArityFullMass μ ht (rawV s) 2
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let Z (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant μ (ht₀ s) (fun _ : Fin 2 ↦ rawV s) coarseCovarianceOrder))
      let W₃ (s : ℝ) := ordinaryCumulantNorm 3 (r s) (physicalThirdDefectAtHeat μ (r₀ := r₀)
        hm (ht₀ s) raw.operator s)
      let h (s : ℝ) := a s+(heatContractionConstant : ℝ)*b s
      (r v)^2 ≤ 1/2 →
      (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator ω)) →
      ContinuousOn h (Icc u v) ∧ ContinuousOn b (Icc u v) ∧
        ∀ s ∈ Icc u v, HasDerivAt h (deriv h s) s ∧ HasDerivAt b (deriv b s) s ∧
          ‖deriv h s-2*h s‖ ≤ C*Z s+(16*K+2*heatContractionConstant*m)*(r s)^2*‖b s‖+
            2*‖a s‖^2+heatContractionConstant*‖deriv b s‖ ∧
          ‖deriv b s-(rgCoefficient : ℂ)*(b s)^2‖ ≤
            H*W₃ s+8*‖h s‖*‖b s‖+Kb*(1+m)*(r s)^2*‖b s‖^2 := by
  obtain ⟨C,K,H,hC,hK,hH,hFlow⟩ := exists_physicalOrdinaryMassValidDrifts_le hα hα'
  obtain ⟨Kb,hKb,hRiccati⟩ := exists_covarianceDerivative_riccati_defect_le
  refine ⟨C,K,H,Kb,hC,hK,hH,hKb,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ t hm hr₀ hε hB hδ ht strength counterterm L n Q u v
    μ U₀ U raw r V rawV a b ht₀ Z W₃ h hrHalf hRatio hPost
  have hh (s : ℝ) (hs : s ∈ Icc u v) := @hFlow Ω _ P _ φ W m r₀ ε B δ t hm hr₀ hε hB hδ ht
    strength counterterm L n Q u v hrHalf hRatio hPost s hs
  have hr (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos _) hr₀
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hDeriv (s : ℝ) (hs : s ∈ Icc u v) : HasDerivAt h (deriv h s) s ∧ HasDerivAt b (deriv b s) s ∧
      ‖deriv h s-2*h s‖ ≤ C*Z s+(16*K+2*heatContractionConstant*m)*(r s)^2*‖b s‖+
        2*‖a s‖^2+heatContractionConstant*‖deriv b s‖ ∧
      ‖deriv b s-(rgCoefficient : ℂ)*(b s)^2‖ ≤
        H*W₃ s+8*‖h s‖*‖b s‖+Kb*(1+m)*(r s)^2*‖b s‖^2 := by
    obtain ⟨da,db,hA,hB',hDa,hDb⟩ := hh s hs
    have hH' : HasDerivAt h (da+(heatContractionConstant : ℝ)*db) s := hA.add (hB'.const_mul _)
    have hSmall : (r s)^2 ≤ 1/2 :=
      (pow_le_pow_left₀ (hr s).le (hMon hs.2) 2).trans hrHalf
    refine ⟨hH'.deriv ▸ hH',hB'.deriv ▸ hB',?_,?_⟩
    · rw [hH'.deriv,hB'.deriv]
      exact backwardMeanDerivative_defect_le (sq_pos_of_pos (hr s)) hK hDa
    · rw [hB'.deriv]
      exact hRiccati (a s) (b s) db hm.le (sq_pos_of_pos (hr s)) hSmall hDb
  refine ⟨fun s hs ↦ (hDeriv s hs).1.continuousAt.continuousWithinAt,
    fun s hs ↦ (hDeriv s hs).2.1.continuousAt.continuousWithinAt,hDeriv⟩

end FixedMass
