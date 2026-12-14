import FixedMass.PhysicalCumulantIntervalNorm
import FixedMass.PhysicalGeneratorMeasurable

/-! Weighted integration on a fixed screening interval, with the
generator's measurability supplied by the actual local operator path. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalHeatCumulant_normalized_norm_le_of_local_gap
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ r t a b M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hab : a ≤ b)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D))
    (p : ℕ) (B : ℝ → ℝ≥0∞) :
    let k := Fintype.card I
    let F (s : ℝ) := physicalHeatCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U s)
    let G (s : ℝ) (x : I × Bool → UnitTorus) := physicalFrozenCumulantGenerator P hm hr ht U x s
    (∀ᵐ s ∂(volume.restrict (Ioc a b)), aritySpatialScale r k * endpointAnchoredNorm r p (G s) ≤ B s) →
    aritySpatialScale r k * endpointAnchoredNorm r p (F b) ≤
      aritySpatialScale r k * endpointAnchoredNorm r p (F a) +
        ∫⁻ s in Ioc a b, B s := by
  intro k F G hB
  let ρ (s : ℝ) : Icc a b := ⟨max a (min b s),le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hρ : Measurable ρ :=
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).measurable
  have hρEq (s : ℝ) (hs : s ∈ Ioc a b) : (ρ s).1 = s := by
    change max a (min b s) = s
    rw [min_eq_right hs.2,max_eq_right hs.1.le]
  have hUnit (s : ℝ) (hs : s ∈ Icc a b) : ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s) := by
    obtain ⟨d,hd,h,_,_⟩ := hLocal s hs
    exact h s (Metric.mem_ball_self hd)
  let Y (s : ℝ) (x : I × Bool → UnitTorus) := G (ρ s).1 x
  have hY : Measurable (uncurry Y) := by
    change Measurable ((fun z : Icc a b × (I × Bool → UnitTorus) ↦ G z.1.1 z.2) ∘
      (fun z : ℝ × (I × Bool → UnitTorus) ↦ (ρ z.1,z.2)))
    exact (measurable_physicalFrozenCumulantGenerator_closedInterval P hm hr ht hM U hU hApply hUnit).comp
      ((hρ.comp measurable_fst).prodMk measurable_snd)
  have hEq (x : I × Bool → UnitTorus) : F b x = F a x + ∫ s in Ioc a b, Y s x := by
    have h := physicalHeatCumulant_sub_eq_integral_frozenGenerator P hm hr ht hab hM hD U hU hApply hLocal x
    change F b x-F a x = ∫ s in a..b, G s x at h
    rw [intervalIntegral.integral_of_le hab] at h
    have hInt : (∫ s in Ioc a b, Y s x) = ∫ s in Ioc a b, G s x :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (fun u ↦ G u x) (hρEq s hs)
    rw [hInt]
    linear_combination h
  have hFa : Measurable (F a) := measurable_physicalHeatCumulant P ht _
    (fun _ ↦ measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit a ⟨le_rfl,hab⟩))
  have hBound : ∀ᵐ s ∂(volume.restrict (Ioc a b)), aritySpatialScale r k * endpointAnchoredNorm r p (Y s) ≤ B s := by
    filter_upwards [hB,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s h hs
    change aritySpatialScale r k * endpointAnchoredNorm r p (G (ρ s).1) ≤ B s
    rwa [hρEq s hs]
  exact endpointAnchoredNorm_duhamel_le (volume.restrict (Ioc a b)) r p k (F a) (F b) Y
    hFa hY hEq _ B le_rfl hBound

end FixedMass
