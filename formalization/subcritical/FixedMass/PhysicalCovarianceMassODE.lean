import FixedMass.PhysicalCovarianceMassDefect
import FixedMass.PhysicalCumulantMassDerivative

/-! Local differential equation for the physical zero-mode covariance,
with the third-profile error displayed at the current screened scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalCovarianceMass_hasDerivAt_defect_le {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ s d M D : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
      (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
      (hApply : ∀ f, Measurable (fun ω ↦ U ω f)),
      let r := Real.exp s*r₀
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let H := cutoffHeatLog m hr₀ s
      let V := ordinaryEffectivePath hm r₀ U
      let b (u : ℝ) := physicalArityFullMass P ht (V u) 2
      let a := (r^2 : ℝ) * physicalArityFullMass P ht (V s) 1
      let F (i : Fin 2) := physicalRelativeCumulant P ht (fun _ ↦ V s) (physicalThirdUpwardOrder i)
      let E (i : Fin 2) (z : Fin 5 → UnitTorus) := F i z - (b s)^2 * physicalThirdTreeProfile α r z
      r ≤ 1 →
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u)) →
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖V u ω‖ ≤ D) →
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr₀ u‖ ≤ D) →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V s) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V s) x) →
      ∃ db : ℂ, HasDerivAt b db s ∧ ‖db -
        (Real.exp (-(m*r^2)) : ℂ) * ((8*taggedHeatI 1 (r^2)+4*taggedHeatJ 1 (r^2) : ℝ)*(b s)^2+8*a*b s)‖ ≤
        C * ∑ i : Fin 2, ordinaryCumulantNorm 3 r (E i) := by
  obtain ⟨C,hC,h⟩ := exists_physicalCovarianceMassDefect_le hα hα₁
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r₀ s d M D hm hr₀ hd hM hD U hU hApply
    r ht H V b a F E hr₁ hUnit hVb hHeat hS
  have hs : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hVm (f : UnitTorusL2) : Measurable (fun ω ↦ V s ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr₀ U hM hU hApply (hUnit s hs) f
  let db := ∫ x : Fin 2 × Bool → UnitTorus, physicalFrozenCumulantGenerator P hm hr₀ ht U x s
  refine ⟨db,?_,?_⟩
  · exact physicalHeatCumulant_fullMass_hasDerivAt (I := Fin 2) P hm hr₀ ht hd hM hD U hU hApply
      hUnit hVb hHeat
  · dsimp only [db]
    simp_rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    exact @h Ω _ P _ m r₀ D hm.le hr₀ hD s (V s) hVm (hVb s hs) hr₁ hS

end FixedMass

