import FixedMass.PhysicalNormalizedMeanClockDrift
import FixedMass.PhysicalMeanDriftUniform

/-! The physical mean drift for shooting, with its constant fixed before the choice of mean band. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Topology

noncomputable section
namespace FixedMass

local instance physicalMeanClockUniformDriverUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalMeanClock_uniform_drift {α strength m Bmass Zinit : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1/4) (hStrength : 0 < strength) (hm : 0 < m)
    (hBmass : 0 ≤ Bmass) (hZinit : 0 ≤ Zinit) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Aband Pz : ℝ}, 0 ≤ Aband → 0 ≤ Pz → ∀ k : ℕ, ∀ᶠ ε in cutoffFilter,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ B δ θ : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hB : 0 ≤ B)
        (hδ : 0 < δ) (hθ : 0 < θ) (counterterm : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius)
        {u v : ℝ},
      let L := logCutoff ε
      let g := coupling strength ε
      let Λ := (1+Real.log L)^k
      let μ := physicalScreeningProductLaw P L Q
      let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm U₀ Q
      let raw := physicalScreeningOnProduct m hm U₀ Q
      let r (s : ℝ) := Real.exp s*r₀
      let rawV := ordinaryEffectivePath hm r₀ raw.operator
      let b (s : ℝ) := physicalArityFullMass μ hθ (rawV s) 2
      let ht (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let Z (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2)
        (physicalRelativeCumulant μ (ht s) (fun _ : Fin 2 ↦ rawV s) coarseCovarianceOrder))
      let A (s : ℝ) := physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        Q (unitTorusConstantDomain : UnitTorusL2) (counterterm,s)
      (r v)^2 ≤ 1/2 →
      (r v)^2 ≤ (1+δ/2)*(r u)^2 →
      (∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos u) hr₀) (3*δ) (U.operator ω)) →
      r v ≤ terminalPhysicalRadius ε → 0 ≤ u →
      ∀ s ∈ Ioo u v, |A s| ≤ Aband*g^2 → ‖b s‖ ≤ Bmass*g^2 →
        Z s ≤ Zinit*g^2*Real.exp (-2*s)+Pz*Λ^2*g^4 →
        ∃ d : ℝ, HasDerivAt A d s ∧ |d-2*A s| ≤ K*g^2 := by
  obtain ⟨C,D,hC,hD,hActual⟩ := exists_physicalNormalizedMeanClock_drift hα hα'
  let K := C*Zinit+2*heatContractionConstant*Bmass+1
  have hHeat := heatContractionConstant_pos.le
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro Aband Pz hAband hPz k
  filter_upwards [eventually_physicalMeanDrift_uniform_of_projected
    hStrength hm.le hBmass hZinit hC hD hAband hPz k] with ε hNum
  intro Ω _ P _ φ W r₀ B δ θ hr₀ hε hB hδ hθ counterterm n Q u v
    L g Λ μ U₀ U raw r rawV b ht Z A hHalf hRatio hEntry hRad hU s hs hA hb hZ
  obtain ⟨d,hEq,hHas,hDrift⟩ := hActual φ W hm hr₀ hε hB hδ hθ strength counterterm L Q
    hHalf hRatio hEntry s hs
  rw [hEq] at hDrift
  have hStep : r s ≤ terminalPhysicalRadius ε := (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr hs.2.le) hr₀.le).trans hRad
  have hhs : 0 ≤ s := hU.trans hs.1.le
  have hAs : ‖(A s : ℂ)‖ ≤ Aband*g^2 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hBound := hNum hhs (mul_pos (Real.exp_pos s) hr₀) hStep hAs hb hZ hDrift
  have hRe : (d-2*(A s : ℂ)).re = d.re-2*A s := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,zero_mul,sub_zero]
  refine ⟨d.re,hHas,?_⟩
  rw [← hRe]
  exact (Complex.abs_re_le_norm _).trans hBound

end FixedMass
