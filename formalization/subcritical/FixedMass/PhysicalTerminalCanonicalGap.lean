import FixedMass.PhysicalTerminalGapTestMoment
import FixedMass.PhysicalCoupledPoissonCanonicalLawPullback

/-! The pointwise spectral gap transfers to the very same canonical rough
operator via projection of the marked supply. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalGap_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem CanonicalTerminalRoughInput.eventually_gap_of_operator_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m δ strength Bclamp : ℝ} (hm : 0 < m) (hBclamp : 0 ≤ Bclamp)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (rough : CanonicalTerminalRoughInput ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) m hm strength)
    (hU : ∀ᶠ ε in cutoffFilter, ∀ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)),
      rough.operator.U ε p = (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator
          (p.1,p.2 ε))
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p)) :
    ∀ᶠ ε in cutoffFilter, rough.operator.τ ε ≤ 1 ∧
      ∀ᵐ p ∂((P : Measure Ω).prod (screeningSupply terminalLogScale q)), ∀ v : UnitTorusDomain,
        (δ/rough.operator.τ ε)*‖(v : UnitTorusL2)‖^2 ≤
          (⟪(v : UnitTorusL2),screenedOperator m (rough.operator.τ ε) hm
            (rough.operator.τ_pos ε) (rough.operator.U ε p) v⟫_ℂ).re := by
  filter_upwards [hGap,rough.time,terminalLogScale_eventually_eq,hU] with ε hGap' hTime hLε hUε
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  have hτ : rough.operator.τ ε = r^2 := hTime.trans (congrArg (fun x ↦ (finalRadius x)^2) hLε.symm)
  refine ⟨hτ.le.trans (pow_le_one₀ hr.le (terminalPhysicalRadius_le_one ε)),?_⟩
  let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
  let pε (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)) := (p.1,p.2 ε)
  have hMP : MeasurePreserving pε ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) μ := by
    simpa only [hLε] using measurePreserving_screeningSupply_projection terminalLogScale q (P : Measure Ω) ε
  filter_upwards [hMP.quasiMeasurePreserving.ae hGap'] with p hp
  rw [hUε p]
  have hGapRewrite {s t : ℝ} (h : s = t) (hs : 0 < s) (ht : 0 < t) (U : UnitTorusOperator) :
      (∀ v : UnitTorusDomain, (δ/t)*‖(v : UnitTorusL2)‖^2 ≤ (⟪(v : UnitTorusL2),screenedOperator m t hm ht U v⟫_ℂ).re) →
        (∀ v : UnitTorusDomain, (δ/s)*‖(v : UnitTorusL2)‖^2 ≤ (⟪(v : UnitTorusL2),screenedOperator m s hm hs U v⟫_ℂ).re) := by
    subst t
    exact id
  exact hGapRewrite hτ (rough.operator.τ_pos ε) (pow_pos hr 2) _ hp

end
end FixedMass
