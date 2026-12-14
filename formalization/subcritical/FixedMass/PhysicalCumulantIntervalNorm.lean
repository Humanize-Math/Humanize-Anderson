import FixedMass.PhysicalCumulantDuhamel
import FixedMass.PhysicalCumulantMeasurability
import PAM4D.WilsonAnchoredTimeIntegral

/-! Weighted integration of the literal frozen physical generator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalHeatCumulant_normalized_norm_le_on_flow_interval
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ r t a b M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hab : a ≤ b)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D))
    (p : ℕ) (hGen : Measurable (fun z : ℝ × (I × Bool → UnitTorus) ↦
      physicalFrozenCumulantGenerator P hm hr ht U z.2 z.1)) (B : ℝ → ℝ≥0∞) :
    let k := Fintype.card I
    let F (s : ℝ) := physicalHeatCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U s)
    let Y (s : ℝ) (x : I × Bool → UnitTorus) := physicalFrozenCumulantGenerator P hm hr ht U x s
    (∀ᵐ s ∂(volume.restrict (Ioc a b)), aritySpatialScale r k * endpointAnchoredNorm r p (Y s) ≤ B s) →
    aritySpatialScale r k * endpointAnchoredNorm r p (F b) ≤
      aritySpatialScale r k * endpointAnchoredNorm r p (F a) +
        ∫⁻ s in Ioc a b, B s := by
  intro k F Y hB
  obtain ⟨d,hd,hUnit,_,_⟩ := hLocal a ⟨le_rfl,hab⟩
  have hVa := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply
    (hUnit a (Metric.mem_ball_self hd))
  have hFa : Measurable (F a) := measurable_physicalHeatCumulant P ht _ (fun _ ↦ hVa)
  have hEq (x : I × Bool → UnitTorus) : F b x = F a x + ∫ s in Ioc a b, Y s x := by
    have h := physicalHeatCumulant_sub_eq_integral_frozenGenerator P hm hr ht hab hM hD U hU hApply hLocal x
    change F b x-F a x = ∫ s in a..b, Y s x at h
    rw [intervalIntegral.integral_of_le hab] at h
    linear_combination h
  exact endpointAnchoredNorm_duhamel_le (volume.restrict (Ioc a b)) r p k (F a) (F b) Y
    hFa hGen hEq _ B le_rfl hB

end FixedMass
