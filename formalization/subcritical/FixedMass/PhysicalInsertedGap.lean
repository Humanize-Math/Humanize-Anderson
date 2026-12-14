import FixedMass.PhysicalInsertedMeanVariation

/-! A fresh marked insertion subtracts a nonnegative multiplication potential.
The physical pre-update gap therefore holds throughout the inserted period. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem ae_physicalInsertedGap_of_prefixGap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m δ : ℝ} (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (L : ℝ)
    (hPre : ∀ᵐ ω ∂P, physicalScreeningGapAt m hm q.radius_pos δ (U.operator ω)) :
    let μ := P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
    let U₀ : ScreeningPotentialSection (Ω × UnitTorusCandidate) := U.reindex Prod.fst measurable_fst
    let M := U₀.incrementSection m hm q Prod.snd measurable_snd
    ∀ᵐ p ∂μ, ∀ t : ℝ, 0 ≤ t →
      physicalScreeningGapAt m hm q.radius_pos δ ((U₀.subtractScaled M t).operator p) := by
  intro μ U₀ M
  let ν := poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hMP : MeasurePreserving (Prod.fst : Ω × UnitTorusCandidate → Ω) μ P := by
    refine ⟨measurable_fst,?_⟩
    change (P.prod ν).map Prod.fst = P
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  filter_upwards [hMP.quasiMeasurePreserving.ae hPre] with p hp
  intro t ht u
  let z := (u : UnitTorusL2)
  let T := regularizedFree m (q.radius^2) hm (pow_pos q.radius_pos 2) u
  let D := (⟪z,M.operator p z⟫_ℂ).re
  have hD : 0 ≤ D := by
    dsimp only [D]
    rw [M.re_inner_operator]
    apply integral_nonneg
    intro x
    exact mul_nonneg (addScreeningPotential_nonneg ..) (sq_nonneg _)
  have h0 := hp u
  change (δ/q.radius^2)*‖z‖^2 ≤ (⟪z,T-U.operator p.1 z⟫_ℂ).re at h0
  change (δ/q.radius^2)*‖z‖^2 ≤
    (⟪z,screenedOperator m (q.radius^2) hm (pow_pos q.radius_pos 2) ((U₀.subtractScaled M t).operator p) u⟫_ℂ).re
  rw [ScreeningPotentialSection.subtractScaled_operator]
  change _ ≤ (⟪z,T-(U₀.operator p z-(t:ℂ) • M.operator p z)⟫_ℂ).re
  rw [show T-(U₀.operator p z-(t:ℂ) • M.operator p z) =
      (T-U₀.operator p z)+(t:ℂ) • M.operator p z by abel,
    inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ScreeningPotentialSection.operator_reindex]
  exact h0.trans (le_add_of_nonneg_right (show 0 ≤ t*D from mul_nonneg ht hD))

end FixedMass
