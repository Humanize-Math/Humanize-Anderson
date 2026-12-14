import FixedMass.PhysicalCovarianceMassODE
import FixedMass.PhysicalThirdProfileOrder

/-! The covariance drift error is controlled by one and the same
third-order remainder that occurs in the physical evolution. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_physicalCovarianceMass_hasDerivAt_canonicalDefect_le {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ s d M D : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hd : 0 < d)
      (_hM : 0 ≤ M) (_hD : 0 ≤ D) (U : Ω → UnitTorusOperator)
      (_hU : ∀ ω, ‖U ω‖ ≤ M) (_hApply : ∀ f, Measurable (fun ω ↦ U ω f)),
      let r := Real.exp s*r₀
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U
      let b (u : ℝ) := physicalArityFullMass P ht (V u) 2
      let a := (r^2 : ℝ)*physicalArityFullMass P ht (V s) 1
      let F := physicalRelativeCumulant P ht (fun _ : Fin 3 ↦ V s) taggedThirdCompleteEndpointOrder4.symm
      let E (z : Fin 5 → UnitTorus) := F z-(b s)^2*physicalThirdTreeProfile α r z
      r ≤ 1 →
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u)) →
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖V u ω‖ ≤ D) →
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr₀ u‖ ≤ D) →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V s) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V s) x) →
      ∃ db : ℂ, HasDerivAt b db s ∧ ‖db -
        (Real.exp (-(m*r^2)) : ℂ)*((8*taggedHeatI 1 (r^2)+4*taggedHeatJ 1 (r^2) : ℝ)*(b s)^2+8*a*b s)‖ ≤
        C * ordinaryCumulantNorm 3 r E := by
  obtain ⟨K,hK,h⟩ := exists_physicalCovarianceMass_hasDerivAt_defect_le hα hα'
  refine ⟨2*K,mul_nonneg (by norm_num) hK,?_⟩
  intro Ω _ P _ m r₀ s d M D hm hr₀ hd hM hD U hU hApply r ht V b a F E hr₁ hUnit hVb hHeat hS
  obtain ⟨db,hdb,hErr⟩ := @h Ω _ P _ m r₀ s d M D hm hr₀ hd hM hD U hU hApply hr₁ hUnit hVb hHeat hS
  refine ⟨db,hdb,hErr.trans_eq ?_⟩
  simp_rw [physicalRelativeCumulant_thirdUpwardOrder_eq]
  rw [Fin.sum_univ_two]
  change K*(ordinaryCumulantNorm 3 r E+ordinaryCumulantNorm 3 r E) = _
  ring

end FixedMass
