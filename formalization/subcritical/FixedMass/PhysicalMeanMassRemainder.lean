import FixedMass.PhysicalMeanMassODE
import FixedMass.PhysicalMeanMassError
import FixedMass.PhysicalMeanProfileOrder

/-! The physical mean drift with the actual projected covariance norm
and exact covariance mass as its quantitative error controls. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalMeanMass_hasDerivAt_remainder {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {m r₀ s d M D : ℝ}
      (hm : 0 < m) (hr₀ : 0 < r₀) (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
      (U : Ω → UnitTorusOperator) (_hU : ∀ ω, ‖U ω‖ ≤ M)
      (_hApply : ∀ f, Measurable (fun ω ↦ U ω f)),
      let r (u : ℝ) := Real.exp u*r₀
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U
      let a (u : ℝ) := (r u ^ 2 : ℝ)*physicalArityFullMass P ht (V u) 1
      let b := physicalArityFullMass P ht (V s) 2
      let F := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V s) coarseCovarianceOrder
      (r s)^2 ≤ 1 / 2 →
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u)) →
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖V u ω‖ ≤ D) →
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr₀ u‖ ≤ D) →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V s) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V s) x) →
      ∃ da : ℂ, HasDerivAt a da s ∧ ‖da-(2*a s+(2*heatContractionConstant : ℝ)*b)‖ ≤
        C*ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*(r s)^2) F) +
        (K*Real.exp (-(16*(r s)^2)⁻¹)+2*heatContractionConstant*(m*(r s)^2))*‖b‖ + 2*‖a s‖^2 := by
  obtain ⟨C,K,hC,hK,h⟩ := exists_physicalMeanMass_drift_error hα hα'
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω _ P _ m r₀ s d M D hm hr₀ hd hM hD U hU hApply r ht V a b F hrMax hUnit hVb hHeat hS
  have hr : 0 < r s := mul_pos (Real.exp_pos _) hr₀
  have hα₁ : α < 1 / 2 := by linarith
  have hs : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hVm (f : UnitTorusL2) : Measurable (fun ω ↦ V s ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr₀ U hM hU hApply (hUnit s hs) f
  have hb : (∫ z,F z) = b := integral_physicalRelativeCovariance_eq_arityFullMass P ht hD
    (V s) hVm (hVb s hs) hS
  obtain ⟨hF,B,hB⟩ := physicalRelativeCumulant_measurable_bounded P ht hD
    (fun _ : Fin 2 ↦ V s) coarseCovarianceOrder (fun _ ↦ hVm) (fun _ ↦ hVb s hs)
  have hFI : Integrable F := (integrable_const B).mono' hF.aestronglyMeasurable (.of_forall hB)
  let da := 2*a s+physicalMeanUpwardMass m α (r s) F+(2*Real.exp (-(m*(r s)^2)) : ℝ)*(a s)^2
  refine ⟨da,?_,?_⟩
  · have hh := physicalMeanMass_hasDerivAt P hm hr₀ hα hα₁ hd hM hD U hU hApply hUnit hVb hHeat hS
    simpa only [da,F,physicalRelativeCumulant_meanUpwardOrder_eq] using hh
  · have hh := h hm.le hr hrMax (a s) F hFI
    change ‖da-(2*a s+(2*heatContractionConstant : ℝ)*(∫ z,F z))‖ ≤ _ at hh
    simpa only [hb] using hh

end FixedMass
