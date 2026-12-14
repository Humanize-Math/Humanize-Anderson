import FixedMass.PhysicalOrdinaryMassValidDrifts
import FixedMass.PhysicalArityClockFixedHeat
import FixedMass.PhysicalArityMeanBand

/-! The complex diagonal mass derivative gives the derivative of the
real mean tested by the physical counterterm shooter. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Topology

noncomputable section
namespace FixedMass

local instance physicalNormalizedMeanClockDriftUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalNormalizedMeanClock_drift {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {m r₀ ε B δ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
        (hδ : 0 < δ) (hθ : 0 < θ) (strength counterterm L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
        {u v : ℝ},
      let μ := physicalScreeningProductLaw P L Q
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ Q
      let raw := physicalScreeningOnProduct m hm U₀ Q
      let r (s : ℝ) := Real.exp s*r₀
      let rawV := ordinaryEffectivePath hm r₀ raw.operator
      let a (s : ℝ) := ((r s)^2 : ℝ)*physicalArityFullMass μ hθ (rawV s) 1
      let b (s : ℝ) := physicalArityFullMass μ hθ (rawV s) 2
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let Z (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant μ (ht s) (fun _ : Fin 2 ↦ rawV s) coarseCovarianceOrder))
      let A (s : ℝ) := physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        Q (unitTorusConstantDomain : UnitTorusL2) (counterterm,s)
      (r v)^2 ≤ 1/2 →
      (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator ω)) →
      ∀ s ∈ Ioo u v, ∃ d : ℂ, a s = (A s : ℂ) ∧ HasDerivAt A d.re s ∧
        ‖d-(2*a s+(2*heatContractionConstant : ℝ)*b s)‖ ≤
          C*Z s+(K*Real.exp (-(16*(r s)^2)⁻¹)+2*heatContractionConstant*(m*(r s)^2))*‖b s‖+2*‖a s‖^2 := by
  obtain ⟨C,K,H,hC,hK,hH,hDrift⟩ := exists_physicalOrdinaryMassValidDrifts_le hα hα'
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω _ P _ φ W m r₀ ε B δ θ hm hr₀ hε hB hδ hθ strength counterterm L n Q u v
    μ U₀ U raw r rawV a b ht Z A hHalf hRatio hEntry s hs
  have hr (w : ℝ) : 0 < r w := mul_pos (Real.exp_pos _) hr₀
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hEq (w : ℝ) (hw : w ∈ Icc u v) : a w = (A w : ℂ) := by
    have hGap (p : Ω × (Fin n → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (hr w) δ (U.operator p) :=
      physicalScreeningGapAt_between hm (hr u) (hr w) hδ (hMon hw.1)
        ((pow_le_pow_left₀ (hr w).le (hMon hw.2) 2).trans hRatio) _ (hEntry p)
    have hFixed := physicalArityFullMass_clock_eq_fixedHeat (P := P) hm hr₀ hα hδ hθ U₀ L Q hRatio hEntry w hw
    have hMean := physicalArityFullMass_one_scaled_eq_physicalNormalizedMean
      φ W hm hr₀ (ht w) hδ hB strength counterterm L w Q hGap
    change (((r w)^2 : ℝ) : ℂ)*physicalArityFullMass μ (ht w) (ordinaryEffectivePath hm r₀ U.operator w) 1 =
      Complex.ofReal (physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
         Q (torusOperatorFourierBasis 1 0) (counterterm,w)) at hMean
    rw [hFixed.1,← unitTorusConstantDomain_coe_eq_fourierBasis] at hMean
    simpa only [a,A,Complex.ofReal_pow] using hMean
  obtain ⟨da,db,hDa,_,hDaErr,_⟩ := hDrift φ W hm hr₀ hε hB hδ hθ strength counterterm L Q
    hHalf hRatio hEntry s (Ioo_subset_Icc_self hs)
  have hDre : HasDerivAt (fun w ↦ (a w).re) da.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hDa
  have hLoc : (fun w ↦ (a w).re) =ᶠ[𝓝 s] A := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with w hw
    rw [hEq w (Ioo_subset_Icc_self hw),Complex.ofReal_re]
  exact ⟨da,hEq s (Ioo_subset_Icc_self hs),hDre.congr_of_eventuallyEq hLoc.symm,hDaErr⟩

end FixedMass
