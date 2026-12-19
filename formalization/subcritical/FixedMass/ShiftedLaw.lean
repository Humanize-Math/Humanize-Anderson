import FixedMass.GaussianTilt

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

namespace CountertermShift

variable {ι Ω S Y : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {l : Filter ι} [l.IsCountablyGenerated]

/-- Joint convergence with the constant mode gives convergence under translation.
The limit uses an independent standard normal coordinate. -/
theorem tendsto_translate_test {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : P.map Z = gaussianReal 0 1)
    {X : ι → Ω → Y} {p : ι → ProbabilityMeasure (ℝ × Y)}
    (hp : ∀ᶠ i in l, MeasurePreserving (fun ω => (Z ω, X i ω)) P (p i : Measure (ℝ × Y)))
    {μ : Measure S} [IsProbabilityMeasure μ] {G : S × ℝ → Y}
    {q : ProbabilityMeasure (ℝ × Y)}
    (hq : MeasurePreserving (fun x : S × ℝ => (x.2, G x)) (μ.prod (gaussianReal 0 1))
      (q : Measure (ℝ × Y)))
    (h : Tendsto p l (𝓝 q)) {a : ι → ℝ} {d : ℝ} (ha : Tendsto a l (𝓝 d))
    (f : BoundedContinuousFunction Y ℝ) :
    Tendsto (fun i => ∫ ω, f (X i ω) * weight (a i) (Z ω) ∂P) l
      (𝓝 (∫ x, f (G (x.1,x.2 - d)) ∂μ.prod (gaussianReal 0 1))) := by
  let F : BoundedContinuousFunction (ℝ × Y) ℝ := f.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hp' : ∀ᶠ i in l, (p i : Measure (ℝ × Y)).map Prod.fst = gaussianReal 0 1 := by
    filter_upwards [hp] with i hi
    rw [← hi.map_eq, Measure.map_map measurable_fst hi.measurable]
    exact hZ
  have hq' : (q : Measure (ℝ × Y)).map Prod.fst = gaussianReal 0 1 := by
    rw [← hq.map_eq, Measure.map_map measurable_fst hq.measurable]
    exact Measure.snd_prod
  have hw (b : ℝ) : Measurable (fun x : ℝ × Y => F x * weight b x.1) :=
    F.continuous.measurable.mul ((continuous_weight b).measurable.comp measurable_fst)
  have ht := tendsto_weighted_integral h continuous_fst hp' hq' ha F
  have hG : Measurable G := measurable_snd.comp hq.measurable
  rw [integral_translate_prod (F := fun x => f (G x)) μ d (f.continuous.measurable.comp hG)
    ⟨‖f‖, fun x => f.norm_coe_le_norm (G x)⟩]
  rw [← hq.map_eq, integral_map hq.measurable.aemeasurable (hw d).aestronglyMeasurable] at ht
  apply ht.congr'
  filter_upwards [hp] with i hi
  rw [← hi.map_eq, integral_map hi.measurable.aemeasurable (hw (a i)).aestronglyMeasurable]
  rfl

end CountertermShift
