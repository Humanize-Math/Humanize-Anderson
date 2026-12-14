import FixedMass.PhysicalUniformCumulantBound
import FixedMass.PhysicalCumulantDuhamel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the integrated ordinary spatial cumulant while its
smoothing heat time is fixed. The domination follows from the actual
uniform local resolvent gap. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalHeatCumulant_fullMass_hasDerivAt {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ t s d M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u))
    (hBound : ∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D)
    (hHeat : ∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D) :
    let V := ordinaryEffectivePath hm r₀ U
    let F (u : ℝ) (x : I × Bool → UnitTorus) := physicalHeatCumulant P ht (fun _ : I ↦ V u) x
    let G (u : ℝ) (x : I × Bool → UnitTorus) := physicalFrozenCumulantGenerator P hm hr ht U x u
    HasDerivAt (fun u ↦ ∫ x,F u x) (∫ x,G s x) s := by
  intro V F G
  let X := I × Bool → UnitTorus
  have hs : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hVm (u : ℝ) (hu : u ∈ Metric.ball s d) (f : UnitTorusL2) :
      Measurable (fun ω ↦ V u ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit u hu) f
  have hFm (u : ℝ) (hu : u ∈ Metric.ball s d) : Measurable (F u) :=
    measurable_physicalHeatCumulant P ht _ (fun _ ↦ hVm u hu)
  obtain ⟨A,hA,hFb⟩ := physicalHeatCumulant_measurable_bounded P ht hD
    (fun _ : I ↦ V s) (fun _ ↦ hVm s hs) (fun _ ↦ hBound s hs)
  have hFI : Integrable (F s) := (integrable_const hA).mono' A.aestronglyMeasurable (.of_forall hFb)
  have hGm : Measurable (G s) := by
    change Measurable (fun x : X ↦ physicalFrozenCumulantGenerator P hm hr ht U x s)
    simp_rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_physicalHeatCumulant P ht _
      (fun j f ↦ measurable_ordinaryGeneratorSlots_apply (V s) (hVm s hs) (cutoffHeatLog m hr s) i j f)
  obtain ⟨C,hC,hCb⟩ := exists_physicalGenerator_uniform_bound I ht hD
  have hG (x : X) (u : ℝ) (hu : u ∈ Metric.ball s d) : ‖G u x‖ ≤ C := by
    dsimp only [G]
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    exact @hCb Ω _ P _ (V u) (cutoffHeatLog m hr u) (hHeat u hu) (hVm u hu) (hBound u hu) x
  have hDeriv (x : X) (u : ℝ) (hu : u ∈ Metric.ball s d) : HasDerivAt (fun v ↦ F v x) (G u x) u := by
    let η := d-dist u s
    have hη : 0 < η := sub_pos.mpr (Metric.mem_ball.mp hu)
    have hB (v : ℝ) (hv : v ∈ Metric.ball u η) : v ∈ Metric.ball s d := by
      have hh := Metric.mem_ball.mp hv
      apply Metric.mem_ball.mpr
      exact (dist_triangle v u s).trans_lt (by dsimp only [η] at hh; linarith)
    exact physicalHeatCumulant_hasDerivAt_frozenGenerator P hm hr ht hη hM hD U hU hApply
      (fun v hv ↦ hUnit v (hB v hv)) (fun v hv ↦ hBound v (hB v hv)) (fun v hv ↦ hHeat v (hB v hv)) x
  have hBall : ∀ᶠ u in 𝓝 s, u ∈ Metric.ball s d := Metric.ball_mem_nhds s hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := (volume : Measure X)) hd
    (hBall.mono fun u hu ↦ (hFm u hu).aestronglyMeasurable)
    hFI hGm.aestronglyMeasurable (.of_forall hG) (integrable_const C) (.of_forall hDeriv)).2

end FixedMass

