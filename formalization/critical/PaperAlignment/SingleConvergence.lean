import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! Part II, §19. A total Borel limit and a summable first-moment criterion.
The constants and the starting index may depend on the law. -/
noncomputable section
namespace Critical.Single
open MeasureTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- On a sequence of real numbers with no finite limit, return zero. -/
def readLimit (f : ℕ → X → ℝ) : X → ℝ :=
  {x | ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c)}.indicator
    (fun x => limUnder atTop (fun n => f n x))

omit [MeasurableSpace X] in
theorem readLimit_eq {f : ℕ → X → ℝ} {x : X} {a : ℝ}
    (h : Tendsto (fun n => f n x) atTop (𝓝 a)) : readLimit f x = a := by
  rw [readLimit, Set.indicator_of_mem (show x ∈ {y | ∃ c, Tendsto (fun n => f n y)
    atTop (𝓝 c)} from ⟨a,h⟩)]
  exact h.limUnder_eq

theorem measurable_readLimit {f : ℕ → X → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (readLimit f) :=
  (StronglyMeasurable.limUnder (l := atTop) (fun n => (hf n).stronglyMeasurable)).measurable.indicator
    (measurableSet_exists_tendsto (l := atTop) hf)

theorem ae_zero_of_summable {μ : Measure X} {f : ℕ → X → ℝ}
    (hp : ∀ i x, 0 ≤ f i x) (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ x, f i x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 0) := by
  have ht : (∫⁻ x, ∑' i, ENNReal.ofReal (f i x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hm i).ennreal_ofReal.aemeasurable)]
    have he (i) : (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) = ENNReal.ofReal (∫ x, f i x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hp i)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum (fun i => (hm i).ennreal_ofReal)) ht] with x hx
  have hs' := ENNReal.summable_toReal hx.ne
  simp only [ENNReal.toReal_ofReal (hp _ x)] at hs'
  exact hs'.tendsto_atTop_zero

theorem ae_of_summable_clipped {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {a : ℝ} (hf : ∀ i, Measurable (f i))
    (hs : Summable (fun i => ∫ x, min 1 |f i x - a| ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 a) := by
  let g (i : ℕ) (x : X) := min 1 |f i x - a|
  have hm (i) : Measurable (g i) := measurable_const.min (continuous_abs.measurable.comp ((hf i).sub measurable_const))
  have hp (i x) : 0 ≤ g i x := le_min zero_le_one (abs_nonneg _)
  have hi (i) : Integrable (g i) μ := (integrable_const (1 : ℝ)).mono' (hm i).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hp i x)]; exact min_le_left _ _)
  filter_upwards [ae_zero_of_summable hp hm hi hs] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hx.eventually (gt_mem_nhds (lt_min zero_lt_one hε))] with i h
  rw [Real.dist_eq]
  have hi' : min (1:ℝ) |f i x - a| < min 1 ε := h
  exact lt_of_lt_of_le ((min_lt_iff.mp hi').resolve_left
    (not_lt.mpr (min_le_left _ _))) (min_le_right _ _)

/-- The subtracted zero-mass reading may itself have no finite limit. -/
theorem ae_mass {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {a : ℝ} {b : ℕ → ℝ}
    (hf : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ x, |f i x - ∫ y, f i y ∂μ| ∂μ))
    (hmean : Tendsto (fun i => (∫ y, f i y ∂μ) - b i) atTop (𝓝 a)) :
    ∀ᵐ x ∂μ, Tendsto (fun i => f i x - b i) atTop (𝓝 a) := by
  let g (i : ℕ) (x : X) := |f i x - ∫ y, f i y ∂μ|
  have hm (i) : Measurable (g i) := continuous_abs.measurable.comp ((hf i).sub measurable_const)
  have hg (i) : Integrable (g i) μ := ((hi i).sub (integrable_const _)).abs
  filter_upwards [ae_zero_of_summable (fun i x => abs_nonneg _) hm hg hs] with x hx
  have ht : Tendsto (fun i => f i x - ∫ y, f i y ∂μ) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr hx
  simpa only [zero_add, sub_add_sub_cancel] using ht.add hmean

end Critical.Single
