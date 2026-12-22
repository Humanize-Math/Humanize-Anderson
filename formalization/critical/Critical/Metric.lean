import Critical.BLTest
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
The normalized bounded Lipschitz tests in §2 and the Lévy–Prokhorov
distance. Integrating the thickened level sets costs twice the radius
for their vertical errors and once for the horizontal displacement.
-/
noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
namespace Critical

section Integral
variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

omit [MetricSpace Z] [OpensMeasurableSpace Z] in
private theorem level_integrable (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ) :
    IntegrableOn (fun t => μ.real {x | t ≤ f x}) (Ioc 0 2) := by
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  · have hm : Antitone (fun t => μ.real {x | t ≤ f x}) :=
      fun _ _ hab => measureReal_mono (fun _ hx => hab.trans hx)
    exact hm.measurable.aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

private theorem level_compare {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hd : levyProkhorovDist μ ν < δ)
    {f : Z → ℝ} (hf : Continuous f) (hl : ∀ x y, |f x - f y| ≤ dist x y)
    (t : ℝ) (ht : t ≤ 2) :
    μ.real {x | t ≤ f x + 1} ≤ ν.real {x | t ≤ min (f x + 1 + δ) 2} + δ := by
  let A := {x | t ≤ f x + 1}
  have ha : MeasurableSet A := measurableSet_le measurable_const (hf.add continuous_const).measurable
  have hp := ENNReal.toReal_nonneg.trans hd.le
  have h := left_measure_le_of_levyProkhorovEDist_lt
    ((ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top μ ν)).mpr hd) ha
  have h' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp] at h'
  refine h'.trans (add_le_add (measureReal_mono ?_) le_rfl)
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx
  change t ≤ f z + 1 at hz
  exact le_min (by linarith only [hz,hxz,(abs_le.mp (hl x z)).1]) ht

private theorem integral_sub_le_of_lp_lt (μ ν : Measure Z) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ : ℝ} (hd : levyProkhorovDist μ ν < δ)
    {f : Z → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ dist x y) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ 3 * δ := by
  let g := fun x => f x + 1
  let h := fun x => min (g x + δ) 2
  have hp : 0 ≤ δ := ENNReal.toReal_nonneg.trans hd.le
  have h0 (x) : 0 ≤ g x := by unfold g; linarith only [(abs_le.mp (hb x)).1]
  have h2 (x) : g x ≤ 2 := by unfold g; linarith only [(abs_le.mp (hb x)).2]
  have h0' (x) : 0 ≤ h x := le_min (add_nonneg (h0 x) hp) (by norm_num)
  have h2' (x) : h x ≤ 2 := min_le_right _ _
  have hi (ρ : Measure Z) [IsProbabilityMeasure ρ] : Integrable f ρ := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (.of_forall ?_)
    exact fun x => by rw [Real.norm_eq_abs]; exact hb x
  have hg (ρ : Measure Z) [IsProbabilityMeasure ρ] : Integrable g ρ :=
    (hi ρ).add (integrable_const _)
  have hh : Integrable h ν := by
    refine (integrable_const (2 : ℝ)).mono' (show Continuous h from
      ((hf.add continuous_const).add continuous_const).min continuous_const).aestronglyMeasurable
      (.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (h0' x)).le.trans (h2' x)
  have hc : (∫ x, g x ∂μ) ≤ (∫ x, h x ∂ν) + 2 * δ := by
    rw [(hg μ).integral_eq_integral_Ioc_meas_le (.of_forall h0) (.of_forall h2),
      hh.integral_eq_integral_Ioc_meas_le (.of_forall h0') (.of_forall h2')]
    have hδ : IntegrableOn (fun _ : ℝ => δ) (Ioc 0 2) := integrable_const _
    have ht := setIntegral_mono_on (level_integrable μ g) ((level_integrable ν h).add hδ)
      measurableSet_Ioc (fun t ht => level_compare hd hf hl t ht.2)
    simp only [Pi.add_apply] at ht
    rw [integral_add (level_integrable ν h) hδ, setIntegral_const, Real.volume_real_Ioc,
      smul_eq_mul, sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at ht
    exact ht
  have he : (∫ x, h x ∂ν) ≤ ∫ x, g x + δ ∂ν :=
    integral_mono hh ((hg ν).add (integrable_const δ)) (fun _ => min_le_left _ _)
  rw [integral_add (hg ν) (integrable_const δ), integral_const, measureReal_univ_eq_one, one_smul] at he
  unfold g at hc he
  rw [integral_add (hi μ) (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul] at hc
  rw [integral_add (hi ν) (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul] at he
  linarith only [hc,he]

/-- Every real test bounded by one with Lipschitz constant at most one
changes by at most three times the Lévy–Prokhorov distance. -/
theorem integral_BL_le_three_lp (μ ν : Measure Z) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : Z → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ dist x y) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ 3 * levyProkhorovDist μ ν := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : levyProkhorovDist μ ν < levyProkhorovDist μ ν + ε/3 := by linarith
  have hq : levyProkhorovDist ν μ < levyProkhorovDist μ ν + ε/3 :=
    (levyProkhorovDist_comm ν μ).trans_lt hp
  exact abs_le.mpr ⟨by linarith only [integral_sub_le_of_lp_lt ν μ hq hf hb hl],
    by linarith only [integral_sub_le_of_lp_lt μ ν hp hf hb hl]⟩

end Integral

/-- Probability laws with three times the Lévy–Prokhorov metric. -/
def ScaledLP (Z : Type*) [MeasurableSpace Z] := LevyProkhorov (ProbabilityMeasure Z)

namespace ScaledLP
open TopologicalSpace

section Space
variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

def unscale : ScaledLP Z ≃ LevyProkhorov (ProbabilityMeasure Z) := Equiv.refl _

instance : MetricSpace (ScaledLP Z) where
  dist x y := 3 * dist (unscale x) (unscale y)
  dist_self _ := by simp
  dist_comm x y := by rw [dist_comm (unscale x)]
  dist_triangle x y z := by linarith only [dist_triangle (unscale x) (unscale y) (unscale z)]
  eq_of_dist_eq_zero := by
    intro x y h
    exact unscale.injective (dist_eq_zero.mp (by linarith only [h]))

theorem unscale_lip : LipschitzWith 1 (unscale (Z := Z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  change dist (unscale x) (unscale y) ≤ 3 * dist (unscale x) (unscale y)
  linarith only [dist_nonneg (x := unscale x) (y := unscale y)]

theorem scale_lip : LipschitzWith 3 (unscale (Z := Z)).symm := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  norm_num
  exact le_rfl

/-- Completeness of the ordinary Lévy–Prokhorov metric suffices. -/
instance [CompleteSpace (LevyProkhorov (ProbabilityMeasure Z))] :
    CompleteSpace (ScaledLP Z) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (unscale_lip.uniformContinuous.comp_cauchySeq hu)
  exact ⟨unscale.symm x, (scale_lip.continuous.tendsto x).comp hx⟩

def homeo [SeparableSpace Z] : ScaledLP Z ≃ₜ ProbabilityMeasure Z :=
  (show ScaledLP Z ≃ₜ LevyProkhorov (ProbabilityMeasure Z) from
    ⟨unscale,unscale_lip.continuous,scale_lip.continuous⟩).trans
      homeomorph_probabilityMeasure_levyProkhorov.symm

theorem lp [SeparableSpace Z] (μ ν : ProbabilityMeasure Z) :
    dist (homeo.symm μ) (homeo.symm ν) =
      3 * levyProkhorovDist (μ : Measure Z) (ν : Measure Z) := rfl

end Space

theorem BL {Z : Type*} [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z]
    [SeparableSpace Z] : BLControl (homeo (Z := Z)) := by
  intro x y f hf hb hl
  exact integral_BL_le_three_lp (homeo x : Measure Z) (homeo y : Measure Z) hf hb hl

end ScaledLP
end Critical
